import Voronoi.Exponent.Orient

/-!
# From polar angles to a common frame

The horizontal direction is coded first. A frame for each occupied
box then orients all lines. An earlier small-foot occurrence fixes
their vertical tilts. The unit norm and the current station bound
control the remaining component, giving closeness to the last axis.
-/

namespace Voronoi.Exponent.Nearest.Polar

open Height
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {χ : Option ℕ} {S : Sample E χ} {i : Finset S.label} {a b : S.label}
variable {X N : E} {f : Frame E} {δ ε B r t x : ℝ} {j : Site E}

theorem frames [ProperSpace E] (seed : Frame E) (p : 0 < δ) :
    ∃ (m : ℕ) (c : E → Fin m), ∀ N : E, ‖N‖ = 1 →
      ∃ g : Fin m → Frame E, ∀ T, ‖T‖ = 1 → inner ℝ N T = 0 →
        (g (c T)).N = N ∧ ‖T-(g (c T)).T‖ < δ := by
  obtain ⟨m,c,h⟩ := mesh E 1 p
  refine ⟨m,c,?_⟩
  intro N unit
  have pick (k : Fin m) : ∃ f : Frame E, ∀ T, ‖T‖ = 1 → inner ℝ N T = 0 →
      c T = k → f.N = N ∧ ‖T-f.T‖ < δ := by
    by_cases used : ∃ U, ‖U‖ = 1 ∧ inner ℝ N U = 0 ∧ c U = k
    · obtain ⟨U,u,g,e⟩ := used
      obtain ⟨f,n,t,_⟩ := seed.with_axes unit u g 0
      refine ⟨f,fun T ut _ eq => ⟨n,?_⟩⟩
      rw [t]
      exact h _ _ ut.le u.le (eq.trans e.symm)
    · exact ⟨seed,fun T a b e => (used ⟨T,a,b,e⟩).elim⟩
  choose g ok using pick
  exact ⟨g,fun T a b => ok _ T a b rfl⟩

noncomputable def ray (N X : E) := Frame.direction (h N X)

/-- Single-observation numerical data. No victory condition is needed
for these bounds, so they also apply after displacing a pair. -/
noncomputable def slope (N X : E) := ‖h N X‖ / z N X

structure Reading {α : Type} (L : α → Site E) (N : E) (δ : ℝ) (X : E) (a b : α) : Prop where
  height : 0 < z N X
  pos : 0 < slope N X
  cap : slope N X ≤ δ
  small : ∀ j, j = a ∨ j = b → ‖(L j).foot X‖ ≤ δ*‖h N X‖

theorem Witness.read (w : Witness S N δ i a b) :
    Reading S.L N δ (S.X i) a b := ⟨w.height,w.pos,w.cap,w.small⟩

variable {α : Type} {L : α → Site E} {u v : α}

theorem Reading.unit (w : Reading L N δ X u v) : ‖ray N X‖ = 1 :=
  Frame.dir_unit ((div_pos_iff_of_pos_right w.height).mp w.pos)

theorem Witness.unit (w : Witness S N δ i a b) : ‖ray N (S.X i)‖ = 1 :=
  Frame.dir_unit ((div_pos_iff_of_pos_right w.height).mp w.pos)

theorem perpendicular (unit : ‖N‖ = 1) (X : E) : inner ℝ N (ray N X) = 0 := by
  rw [ray,Frame.direction,real_inner_smul_right,← alt N,Height.right unit,mul_zero]

theorem Reading.tilt (w : Reading L N δ X u v) (unit : ‖N‖ = 1) (small : δ ≤ 1)
    {k : α} (e : k = u ∨ k = v) (same : (L k).Same j) :
    |inner ℝ j.u N| ≤ 2*slope N X := by
  rw [same.angle,real_inner_comm,← alt]
  refine ((L k).tilt unit w.height).trans ?_
  rw [slope,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ w.height.le
  have q : ‖(L k).foot X‖ ≤ δ*‖h N X‖ := w.small _ e
  linarith only [q,mul_le_mul_of_nonneg_right small (norm_nonneg (h N X))]

structure Patch (f : Frame E) (X : E) (B δ r t x : ℝ) : Prop where
  atQuery : X = r • f.V t x
  pos : 0 < r
  low : B/2 ≤ t
  high : t ≤ B
  strip : |x| ≤ δ*B
  size : ‖h f.N X‖ = r*B

theorem scalar (f : Frame E) (X A : E) (p : 0 < z f.N X) (w : 0 < ‖h f.N X‖)
    (perp : inner ℝ f.N A = 0) :
    inner ℝ X A/z f.N X = ‖h f.N X‖/z f.N X * inner ℝ (ray f.N X) A := by
  have e : inner ℝ (h f.N X) A = inner ℝ X A := by
    rw [horizontal,inner_sub_left,real_inner_smul_left,perp,mul_zero,sub_zero]
  rw [ray,Frame.direction,real_inner_smul_left,e]
  field_simp

theorem Reading.patch (w : Reading L f.N δ X u v) (sm : δ ≤ 1/2)
    (mesh : ‖ray f.N X-f.T‖ < δ) :
    ∃ r t x, Patch f X (slope f.N X) δ r t x := by
  have p := w.height
  have g : 0 < ‖h f.N X‖ := (div_pos_iff_of_pos_right p).mp w.pos
  have T := scalar f X f.T p g f.NT
  have v := scalar f X f.e p g f.Ne
  change _ = slope f.N X * _ at T v
  have bound (A : E) (unit : ‖A‖ = 1) :
      |inner ℝ (ray f.N X) A - inner ℝ f.T A| ≤ δ := by
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans (by rw [unit,mul_one]; exact mesh.le)
  have l := bound _ f.normT
  have e := bound _ f.norme
  rw [f.TT] at l
  rw [f.Te,sub_zero] at e
  have u := real_inner_le_norm (ray f.N X) f.T
  rw [w.unit,f.normT,one_mul] at u
  refine ⟨_,_,_,f.coordinates ((real_inner_comm _ _).trans (alt f.N _).symm) p,p,?_,?_,?_,?_⟩
  · rw [T]
    have m : (1:ℝ)/2 ≤ inner ℝ (ray f.N X) f.T :=
      by linarith only [(abs_le.mp l).1,sm]
    linarith only [mul_le_mul_of_nonneg_left m w.pos.le]
  · rw [T]
    exact mul_le_of_le_one_right w.pos.le u
  · rw [v,abs_mul,abs_of_pos w.pos,mul_comm]
    exact mul_le_mul_of_nonneg_right e w.pos.le
  · rw [slope,mul_div_cancel₀ _ p.ne']

theorem aligned (unit : ‖X‖ = 1) (f : Frame E) (forward : 0 ≤ inner ℝ X f.e) :
    ‖X-f.e‖ ≤ 2*(|inner ℝ X f.N|+|inner ℝ X f.T|) := by
  have u := f.norm_bound X
  have a := f.norm_bound (X-f.e)
  have b := real_inner_le_norm X f.e
  rw [unit,abs_of_nonneg forward] at u
  rw [unit,f.norme,one_mul] at b
  rw [inner_sub_left,inner_sub_left,inner_sub_left,f.eN,f.eT,f.ee,sub_zero,sub_zero,
    abs_of_nonpos (sub_nonpos.mpr b)] at a
  linarith only [u,a]

theorem Patch.near (u : Patch f X B δ r t x) (p : 0 < B) (cap : B ≤ 1) (pd : 0 < δ)
    (small : ‖j.foot X‖ ≤ δ*‖h f.N X‖) (forward : 0 ≤ inner ℝ j.u f.e)
    (tilt : |inner ℝ j.u f.N| ≤ δ*B) : ‖j.u-f.e‖ ≤ 16*δ := by
  have sta := (j.sizes X).2.trans small
  rw [u.size,Site.station,u.atQuery,real_inner_smul_right,abs_mul,abs_of_pos u.pos] at sta
  have le : |inner ℝ j.u (f.V t x)| ≤ δ*B := by
    apply (mul_le_mul_iff_right₀ u.pos).mp
    linarith only [sta]
  rw [f.dotV] at le
  have a : |x*inner ℝ j.u f.e| ≤ δ*B := by
    have e := abs_real_inner_le_norm j.u f.e
    rw [j.unit,f.norme,one_mul] at e
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) e).trans u.strip
  have b : |inner ℝ j.u f.T| ≤ 6*δ := by
    have sign := abs_sub (inner ℝ j.u f.N + t*inner ℝ j.u f.T+x*inner ℝ j.u f.e)
      (x*inner ℝ j.u f.e)
    rw [add_sub_cancel_right] at sign
    have h := abs_sub (inner ℝ j.u f.N + t*inner ℝ j.u f.T) (inner ℝ j.u f.N)
    rw [add_sub_cancel_left,abs_mul,abs_of_pos (by linarith only [p,u.low] : 0 < t)] at h
    apply (mul_le_mul_iff_right₀ p).mp
    linarith only [a,h,le,sign,tilt,
      mul_le_mul_of_nonneg_right u.low (abs_nonneg (inner ℝ j.u f.T))]
  linarith only [aligned j.unit f forward,b,tilt,pd,mul_le_of_le_one_right pd.le cap]

end Voronoi.Exponent.Nearest.Polar
