import Voronoi.ContactOrder.Basic

/-!
# A radius gap forces displacement even without a common winning line
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

section Balls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X Y Q U V : E} {r R : ℝ}

/-- After multiplication by R - r the entire exposed part of the small sphere
lies in a ball. A statement without division also covers equal radii. -/
theorem cap_radius (p : 0 ≤ r) (s : r ≤ R)
    (a : ‖X-Q‖ = r) (b : R ≤ ‖Y-Q‖) :
    ‖(R-r) • (X-Q) + r • (X-Y)‖^2 ≤
      r*R * (‖X-Y‖^2-(r-R)^2) := by
  have t := pow_le_pow_left₀ (p.trans s) b 2
  rw [show Y-Q = (X-Q)-(X-Y) by abel,norm_sub_sq_real,a] at t
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr s),abs_of_nonneg p,a]
  linarith only [mul_le_mul_of_nonneg_left t (mul_nonneg p (sub_nonneg.mpr s))]

theorem cap_diameter (p : 0 ≤ r) (s : r ≤ R)
    (u : ‖X-U‖ = r) (v : ‖X-V‖ = r) (a : R ≤ ‖Y-U‖) (b : R ≤ ‖Y-V‖) :
    (R-r)^2 * dist U V ^ 2 ≤ 4*r*R * (‖X-Y‖^2-(r-R)^2) := by
  let f := fun Q => (R-r) • (X-Q) + r • (X-Y)
  have e : f V - f U = (R-r) • (U-V) := by unfold f; module
  have m := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f V) (f U)) 2
  rw [e,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← dist_eq_norm] at m
  have x : ‖f U‖^2 ≤ _ := cap_radius p s u a
  have y : ‖f V‖^2 ≤ _ := cap_radius p s v b
  linarith only [m,x,y,sq_nonneg (‖f U‖-‖f V‖)]

end Balls

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}

theorem avoids_contact (a : j ∈ S.M) (i : Finset S.label) (x : S.label) :
    S.r j ≤ ‖S.X j-S.Q i x‖ := by
  obtain ⟨y,h⟩ := card_pos.mp (show 0 < j.card by rw [S.s.size j a]; omega)
  have e : ‖(S.L y).residual (S.X j)‖ = S.r j := (S.s.mark _ a).radius y h
  have t := (S.s.mark _ a).wins.win h x
  have z : S.r j ^ 2 ≤ ‖(S.L x).residual (S.X j)‖^2 := by
    rw [← e,Site.distance,Site.distance]
    change (S.L x).score (S.X j) ≤ (S.L y).score (S.X j) at t
    linarith only [t]
  exact le_of_sq_le_sq (z.trans ((S.L x).closest (S.X j) ((S.L x).station (S.X i))))
    (norm_nonneg _)

/-- The diameter at the smaller sphere is controlled by the displacement
in (E1) for any two marks, even with no shared labels. -/
theorem disparity (a : i ∈ S.M) (b : j ∈ S.M) (s : S.r i ≤ S.r j) :
    (S.r j-S.r i)^2 * S.d i ^ 2 ≤
      4*S.r i*S.r j * (‖S.X i-S.X j‖^2-(S.r i-S.r j)^2) := by
  obtain ⟨x,h,y,g,d⟩ := (S.s.mark i a).attained
  change dist (S.Q i x) (S.Q i y) = S.d i at d
  rw [← d]
  exact cap_diameter (S.positive_r i a).le s ((S.s.mark i a).radius x h)
    ((S.s.mark i a).radius y g) (avoids_contact b i x) (avoids_contact b i y)

/-- The nonnegative square root of the invariant in (E1).
No triangle inequality is assumed for this function. -/
def displacement (S : Sample R3 χ) (i j : Finset S.label) :=
  Real.sqrt (‖S.X i-S.X j‖^2-(S.r i-S.r j)^2)

theorem displacement_nonneg (S : Sample R3 χ) (i j : Finset S.label) :
    0 ≤ displacement S i j := Real.sqrt_nonneg _

theorem radius_diff (a : i ∈ S.M) (b : j ∈ S.M) :
    S.r i-S.r j ≤ ‖S.X i-S.X j‖ := by
  obtain ⟨x,h⟩ := card_pos.mp (show 0 < j.card by rw [S.s.size j b]; omega)
  have f : ‖S.X j-S.Q j x‖ = S.r j := (S.s.mark _ b).radius x h
  linarith only [f,avoids_contact a j x,
    norm_sub_le_norm_sub_add_norm_sub (S.X i) (S.X j) (S.Q j x)]

theorem displacement_sq (a : i ∈ S.M) (b : j ∈ S.M) :
    displacement S i j ^ 2 = ‖S.X i-S.X j‖^2-(S.r i-S.r j)^2 := by
  have t := radius_diff b a
  rw [norm_sub_rev] at t
  have h := abs_le.mpr ⟨show -‖S.X i-S.X j‖ ≤ S.r i-S.r j by linarith only [t],
    radius_diff a b⟩
  apply Real.sq_sqrt
  rw [sub_nonneg,← sq_abs (S.r i-S.r j)]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem smaller_diameter (a : i ∈ S.M) (b : j ∈ S.M) (s : 2*S.r i ≤ S.r j) :
    S.r j * S.d i ^ 2 ≤ 16*S.r i * displacement S i j ^ 2 := by
  have p := S.positive_r i a
  have q := S.positive_r j b
  have u := disparity a b (by linarith only [s,p])
  have g : ‖S.X i-S.X j‖^2-(S.r i-S.r j)^2 ≤ displacement S i j ^ 2 :=
    (displacement_sq a b).ge
  have l : S.r j ≤ 2*(S.r j - S.r i) := by linarith only [s]
  apply le_of_mul_le_mul_left _ q
  linarith only [u,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q.le l 2) (sq_nonneg (S.d i)),
    mul_le_mul_of_nonneg_left g (mul_pos p q).le]

theorem station_displacement (a : i ∈ S.M) (b : j ∈ S.M) (p : x ∈ i) (q : x ∈ j) :
    dist (S.Q i x) (S.Q j x) ≤ displacement S i j := by
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (displacement_nonneg _ _ _)
  rw [displacement_sq a b,← invariant a b p q]
  exact le_add_of_nonneg_right (mul_nonneg (mul_pos (S.positive_r i a) (S.positive_r j b)).le
    (sq_nonneg _))

/-- If the radii differ by a factor of sixteen, a shared pair already
has short chords at both ends on the scale of its displacement. -/
theorem shared_chord (a : S.Hit i x y) (b : S.Hit j x y) (s : 16*S.r i ≤ S.r j) :
    S.d i ≤ displacement S i j ∧
    dist (S.Q j x) (S.Q j y) ≤ 3*displacement S i j := by
  have p := S.positive_r i a.mem
  have d : S.d i ≤ displacement S i j := by
    apply le_of_sq_le_sq _ (displacement_nonneg _ _ _)
    apply le_of_mul_le_mul_left _ (S.positive_r j b.mem)
    exact (smaller_diameter a.mem b.mem (by linarith only [s,p])).trans
      (mul_le_mul_of_nonneg_right s (sq_nonneg _))
  have u : dist (S.Q i x) (S.Q i y) ≤ S.d i := (S.s.mark _ a.mem).spread _ a.left _ a.right
  have v := station_displacement a.mem b.mem a.left b.left
  rw [dist_comm] at v
  refine ⟨d,?_⟩
  linarith only [d,u,v,station_displacement a.mem b.mem a.right b.right,
    dist_triangle (S.Q j x) (S.Q i x) (S.Q j y),
    dist_triangle (S.Q i x) (S.Q i y) (S.Q j y)]

end
end Voronoi.ContactOrder
