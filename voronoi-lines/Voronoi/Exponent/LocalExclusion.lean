import Voronoi.Exponent.LocalSpeed

/-!
# No interleaving edges in the close test

The graph is finite and only the selected vertices are tested. The
first statement allows other verifications of the speed and gradient
bounds, including in coordinates adapted to distant centers.
-/

namespace Voronoi.Exponent

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} {S : α → Site E} {V : Finset α} {G : α → α → Prop}
variable {θ r w ε : ℝ} {a b c d : α}

def NoAlternation (G : α → α → Prop) (V : Finset α) (p : α → ℝ) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V, G a b → G c d →
    p a < p c → p c < p b → p b < p d → False

/-- At each edge the height of the chosen strict win is continuous
throughout the indicated interval. -/
structure Box.Realized (q : Box E) (S : α → Site E) (V : Finset α)
    (G : α → α → Prop) (θ r w : ℝ) : Prop where
  directions : ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
    -1 < inner ℝ (S i).u (S j).u ∧ inner ℝ (S i).u (S j).u < 1
  win : ∀ a ∈ V, ∀ b ∈ V, G a b →
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc (θ-r) (θ+r)) ∧
      ∀ t ∈ Icc (θ-r) (θ+r), g t ∈ Ioo (-w) w ∧
        ∃ x ∈ Icc (-w) w, q.F (S b) t (g t) x = q.F (S a) t (g t) x ∧
          ∀ i ∈ V, i ≠ a → i ≠ b → q.F (S i) t (g t) x < q.F (S a) t (g t) x

theorem Box.Realized.exclude {q : Box E}
    (h : Realized q S V G θ r w) (p : α → ℝ)
    (tests : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V, G a b → G c d →
      p a < p c → p c < p b → p b < p d →
        ∃ L v, Test q (S a) (S b) (S c) (S d) θ r w L v) :
    NoAlternation G V p := by
  intro a ha b hb c hc d hd ab cd ac cb bd
  obtain ⟨L,v,test⟩ := tests _ ha _ hb _ hc _ hd ab cd ac cb bd
  have ne {i j : α} (g : p i < p j) : i ≠ j := fun eq => g.ne (congrArg _ eq)
  obtain ⟨lo,hi⟩ := h.directions _ hb _ hc (ne cb).symm
  obtain ⟨g,cont,first⟩ := h.win _ ha _ hb ab
  obtain ⟨k,_,second⟩ := h.win _ hc _ hd cd
  obtain ⟨y,x,hx,tie,beats⟩ := second θ
    ⟨sub_le_self _ test.radius.le,le_add_of_nonneg_right test.radius.le⟩
  refine test.exclude lo hi g cont ?_ y ⟨x,hx,tie,beats _ hb (ne cb).symm (ne bd),
    beats _ ha (ne ac) (ne (ac.trans (cb.trans bd)))⟩
  intro t ht
  obtain ⟨u,x,hx,eq,win⟩ := first _ ht
  exact ⟨u,x,hx,eq,(win _ hc (ne ac).symm (ne cb)).trans_eq eq.symm,
    (win _ hd (ne (ac.trans (cb.trans bd))).symm (ne bd).symm).trans_eq eq.symm⟩

namespace Local

variable {s : Scale E} {f : Frame E} {O T : E} {u z K η ξ : ℝ} {dir : Transverse f T u z}
variable {p : α → ℝ} {I : Set ℝ}

theorem exclude (realized : Box.Realized (affine s O dir) S V G θ r w)
    (pr : 0 < r) (pw : 0 < w) (small : ε ≤ 1/8) (margin : 4*ε ≤ ‖s.P f.e‖)
    (positive : ∀ i ∈ V, ∀ j ∈ V, p j < p i → Positive s f O T (S i) (S j) θ r w ε)
    (rates : ∀ i ∈ V, ∀ j ∈ V, p j < p i →
       ∃ L v, 0 < v ∧ L*(w-(-w)) < r*v ∧ Speed s O dir (S i) (S j) θ r w L v) :
    NoAlternation G V p := by
  apply realized.exclude
  intro a ha b hb c hc d hd _ _ ac cb bd
  obtain ⟨L,v,pv,budget,vel⟩ := rates _ hb _ hc cb
  have five : Five s f O T (S a) (S b) (S c) (S d) θ r w ε :=
    ⟨positive _ hb _ ha (ac.trans cb),positive _ hc _ ha ac,positive _ hb _ hc cb,
      positive _ hd _ hc (cb.trans bd),positive _ hd _ hb bd⟩
  exact ⟨L,v,five.test dir pr pw small margin pv budget vel⟩

structure Close (s : Scale E) (O : E) (dir : Transverse f T u z) (S : α → Site E)
    (V : Finset α) (θ K ξ η ε : ℝ) (I : Set ℝ) : Prop where
  big : 1 ≤ K
  unit : ‖T‖ = 1
  transverse : 1 ≤ K*u
  pt : 0 < θ
  width : 0 < η
  tiny : η ≤ 1
  small : ε ≤ 1/8
  margin : 4*ε ≤ ‖s.P f.e‖
  narrow : 2*(ξ+3*(1+K^2)*θ) ≤ 1/(4*K^2)
  interval : Icc (θ-θ/2) (θ+θ/2) ⊆ I
  aligned : ∀ i ∈ V, Aligned f.N (s.A (S i) O) K ξ
  bound : ∀ i ∈ V, ‖s.v (S i)‖ ≤ K
  estimate : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → Estimate s f O T (S i) (S j) K η ε (η/32) I

theorem Close.order (h : Close s O dir S V θ K ξ η ε I)
    (win : Box.Realized (affine s O dir) S V G θ (θ/2) (η*θ/4)) :
    ∃ p : α → ℝ, InjOn p (V : Set α) ∧ NoAlternation G V p := by
  let p := fun i => slope s f O T θ (S i)
  have theta : θ ∈ I := h.interval ⟨sub_le_self _ (half_pos h.pt).le,
    le_add_of_nonneg_right (half_pos h.pt).le⟩
  refine ⟨p,?_,exclude win (half_pos h.pt) (div_pos (mul_pos h.width h.pt)
    (by norm_num)) h.small h.margin ?_ ?_⟩
  · intro i hi j hj eq
    by_contra neq
    exact (h.estimate i hi j hj neq).different theta (zero_le_one.trans h.big)
      h.width.le h.small eq
  · intro i hi j hj lt
    have ne : i ≠ j := fun e => lt.ne (congrArg p e.symm)
    exact (h.estimate _ hi _ hj ne).positive h.pt h.big h.width h.tiny h.small
      le_rfl h.interval lt
  · intro i hi j hj _
    exact ⟨_,_,one_div_pos.mpr (zero_lt_one.trans_le h.big),budget h.big h.pt h.tiny,
      speed dir h.big h.transverse h.pt h.tiny h.unit h.narrow
        (h.aligned _ hi) (h.aligned _ hj) (h.bound _ hi) (h.bound _ hj)⟩

end Local
end Voronoi.Exponent
