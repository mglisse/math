import Voronoi.Exponent.PolarAxes

/-!
# Uniform choices and intervals for the angular test

Extend each observed slope interval on the high side so its
width suffices for the two-monomial lemma. Reserve just one earlier
observation for the vertical tilts. The sign of an edge is coded
at the prescribed central slope of each enlarged interval.
-/

namespace Voronoi.Exponent.Nearest.Polar

open Angular Height Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q b : ℕ}

structure Parameters (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : ℕ) where
  d : Decomposition E q
  ε : ℝ
  tiny : ε ≤ 1/1000
  K : ℝ
  M : ℝ
  u : ℝ
  v : ℝ
  tune : Tune d.factor K M ε u v

namespace Parameters

theorem exists_of (d : Decomposition E q) : Nonempty (Parameters E q) := by
  obtain ⟨K,M,u,v,e,p,g⟩ := Angular.tune d.factor d.enough
  exact ⟨d,min e (1/1000),min_le_right _ _,K,M,u,v,g _ (lt_min p (by norm_num)) (min_le_left _ _)⟩

variable (p : Parameters E q)
noncomputable def δ := p.ε/16
noncomputable def L := (p.d.m:ℝ)*p.d.m+16
noncomputable def G := 200*p.L+4/p.δ

theorem pos : 0 < p.δ := by linarith only [p.tune.pos,show p.δ = p.ε/16 from rfl]
theorem small : p.δ ≤ 1/16 := by rw [δ]; linarith only [p.tiny]
theorem method : 16*p.δ = p.ε := by rw [δ]; ring
theorem extend : 16 ≤ p.L := le_add_of_nonneg_left (mul_self_nonneg _)
theorem wide : (p.d.m:ℝ)*p.d.m < p.L := by simp [L]
theorem scale : 200*p.L ≤ p.G :=
  le_add_of_nonneg_right (div_nonneg (by norm_num) p.pos.le)
theorem large : 2 ≤ p.G := by linarith only [p.scale,p.extend]
theorem tilt : 4 ≤ p.δ*p.G := by
  have pos := p.pos
  have a : 0 < p.L := by linarith only [p.extend]
  rw [G,mul_add,mul_div_cancel₀ _ pos.ne']
  exact le_add_of_nonneg_left (by positivity)

end Parameters

structure Intervals (p : Parameters E q) (a c : Fin b → ℝ) : Prop where
  pos : ∀ t, 0 < a t
  valid : ∀ t, a t ≤ c t
  small : ∀ t, a t ≤ p.δ
  sep : ∀ ⦃t u⦄, t < u → p.G*c t ≤ a u

namespace Intervals

variable {p : Parameters E q} {a c : Fin b → ℝ} (I : Intervals p a c)
include I

theorem positive (t) : 0 < c t := (I.pos t).trans_le (I.valid t)

theorem low {s t : Fin b} (lt : s < t) : 2*c s ≤ p.δ*(a t/2) := by
  have b := mul_le_mul_of_nonneg_right p.tilt (I.positive s).le
  linarith only [b,mul_le_mul_of_nonneg_left (I.sep lt) p.pos.le]

theorem spans {n : ℕ} (T : Fin n ↪o Fin b) :
    Spans (fun j => a (T j)/2) (fun j => p.L*c (T j)) p.d.m := by
  have pp : 0 ≤ p.L := by linarith only [p.extend]
  constructor
  · exact fun _ => half_pos (I.pos _)
  · intro j
    linarith only [I.small (T j),p.small]
  · intro j
    exact (mul_lt_mul_of_pos_right p.wide (half_pos (I.pos (T j)))).trans_le
      (mul_le_mul_of_nonneg_left (by linarith only [I.valid (T j),I.pos (T j)]) pp)
  · intro j
    linarith only [I.valid (T j),I.pos (T j),
      mul_le_mul_of_nonneg_right p.extend (I.positive (T j)).le]
  · intro j k lt
    linarith only [I.sep (T.strictMono lt),
      mul_le_mul_of_nonneg_right p.scale (I.positive (T j)).le]

end Intervals

variable {p : Parameters E q} {a c : Fin b → ℝ}
variable {S : Sample E} {f : Frame E} {L : S.label → Site E} {x y : S.label}

/-- One occurrence in the chosen frame. -/
def Observation (S : Sample E) (f : Frame E) (p : Parameters E q)
    (a c : ℝ) (x y : S.label) :=
  ∃ i, Witness S f.N p.δ i x y ∧ β S f.N i ∈ Icc a c ∧
    ‖ray f.N (S.X i)-f.T‖ < p.δ

theorem Observation.symm {l r : ℝ} (g : Observation S f p l r x y) :
    Observation S f p l r y x := by
  obtain ⟨i,w,z⟩ := g
  exact ⟨i,w.symm,z⟩

theorem two_observations {s k : Fin b} (I : Intervals p a c) (lt : s < k)
    (fst : Observation S f p (a s) (c s) x y)
    (snd : Observation S f p (a k) (c k) x y)
    {j : Site E} (same : (S.L x).Same j) (front : 0 ≤ inner ℝ j.u f.e) :
    Small f j p.ε (4*(a k/2)) := by
  obtain ⟨_,u,⟨_,up⟩,_⟩ := fst
  obtain ⟨i,w,⟨g,_⟩,mesh⟩ := snd
  have small : p.δ ≤ 1 := by linarith only [p.small]
  have low := u.tilt f.normN small (.inl rfl) same
  have lim : |inner ℝ j.u f.N| ≤ p.δ*(a k/2) :=
    low.trans ((mul_le_mul_of_nonneg_left up (by norm_num)).trans (I.low lt))
  obtain ⟨r,t,l,patch⟩ := w.patch (by linarith only [p.small]) mesh
  have foot : ‖j.foot (S.X i)‖ ≤ p.δ*‖h f.N (S.X i)‖ := by
    rw [same.foot]
    exact w.small _ (.inl rfl)
  have tilt := lim.trans (mul_le_mul_of_nonneg_left
    (by linarith only [g,I.pos k] : a k/2 ≤ β S f.N i) p.pos.le)
  refine ⟨(patch.near w.pos (w.cap.trans small) p.pos foot front tilt).trans_eq p.method,?_⟩
  rw [← p.method]
  linarith only [lim,mul_pos p.pos (I.pos k)]


theorem Observation.point {l r : ℝ} (g : Observation S f p l r x y)
    (same : ∀ i, (S.L i).Same (L i)) {V : Finset S.label}
    (roles : ∀ j ∈ V, S.color j = S.color x ∨ S.color j = S.color y) :
    ∃ t ∈ Icc (l/2) (p.L*r), ∃ R w, Point f V L x y p.ε t R w := by
  obtain ⟨i,u,⟨lt,rt⟩,mesh⟩ := g
  obtain ⟨R,t,w,b⟩ := u.patch (by linarith only [p.small]) mesh
  have cmp (k) : slice f (L k) R t w = (S.L k).score (S.X i) := by
    rw [slice,← b.atQuery,(same k).score]
  have low : p.δ*β S f.N i ≤ p.ε*t := by
    rw [← p.method]
    linarith only [mul_le_mul_of_nonneg_left b.low p.pos.le,mul_pos p.pos u.pos]
  have large := mul_le_mul_of_nonneg_right p.extend (u.pos.trans_le rt).le
  refine ⟨t,⟨by linarith only [b.low,lt],by linarith only [b.high,rt,large,u.pos]⟩,
    R,w,⟨b.pos,b.strip.trans low,?_,?_,?_⟩⟩
  · intro j e
    rw [(same j).1]
    have bound := u.small j e
    rw [b.size] at bound
    exact ((S.L j).sizes _).1.trans (bound.trans
      (by linarith only [mul_le_mul_of_nonneg_right low b.pos.le]))
  · rw [cmp,cmp]
    exact u.hit.tie.symm
  · intro j hj ne nf
    rw [cmp,cmp]
    exact u.hit.strict (roles j hj) ne nf

end Voronoi.Exponent.Nearest.Polar
