import Voronoi.Anchors.Margin

/-!
# Comparing points on the sites in a fixed frame
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B : ℝ} {a : Finset S.label → ℝ}

open Height

theorem point {X P Q : R3} (N : R3) (le : ‖X-Q‖^2 ≤ ‖X-P‖^2) :
    (‖Q‖^2-‖P‖^2)/2 ≤ inner ℝ (h N X) (Q-P)+z N X*(z N Q-z N P) := by
  rw [norm_sub_sq_real,norm_sub_sq_real] at le
  rw [← map_sub,alt N (Q-P),← real_inner_smul_left,← inner_add_left,Height.split,inner_sub_right]
  linarith only [le]

theorem wsize (hz : 0 < S.Z N i) : S.Z N i*β S N i = ‖S.W N i‖ := by
  rw [Sample.beta,mul_div_cancel₀ _ hz.ne']

theorem support (hi : i ∈ S.M) (hx : x ∈ i) (j : Finset S.label) (y : S.label)
    (N : R3) (pw : 0 < ‖S.W N i‖) :
    (‖S.Q i x‖^2-‖S.Q j y‖^2)/2 ≤ ‖S.W N i‖ * inner ℝ (S.T N i) (S.Q i x-S.Q j y)
      + S.Z N i*(z N (S.Q i x)-z N (S.Q j y)) := by
  rw [← real_inner_smul_left,Sample.T,← Frame.dir_eq pw]
  exact point N (Sample.ball hi hx _ _)

/-- Test the point of a line nearest the origin at an earlier center. -/
theorem base_point (hi : i ∈ S.M) (hy : y ∈ i) (x : S.label) (N : R3) :
    S.Z N i*(z N (S.L x).p-z N (S.Q i y)) ≤
      ‖S.W N i‖ * (‖(S.L x).p‖+‖S.Q i y‖) + ‖(S.L x).p‖^2/2 := by
  have le : ‖S.X i-S.Q i y‖^2 ≤ ‖S.X i-(S.L x).p‖^2 := by
    have m := pow_le_pow_left₀ (norm_nonneg _) ((S.s.mark _ hi).wins.nearest hy x 0) 2
    simpa only [Site.atStation,zero_smul,add_zero] using m
  have bound := point N le
  unfold Sample.Z Sample.W
  linarith only [bound,sq_nonneg ‖S.Q i y‖,real_inner_le_norm (h N (S.X i)) (S.Q i y-(S.L x).p),
    mul_le_mul_of_nonneg_left (norm_sub_le (S.Q i y) (S.L x).p) (norm_nonneg (h N (S.X i)))]

/-- At the later center the contact can move vertically only by its
station times the tilt of the same line at the earlier center. -/
theorem from_base (unit : ‖N‖ = 1) (hz : 0 < S.Z N i) (x : S.label) (j : Finset S.label) :
    S.Z N i*(z N (S.Q j x)-z N (S.L x).p) ≤
      ‖S.Q j x‖*(‖S.Q i x‖+‖S.W N i‖) := by
  have tilt : |z N (S.L x).u| * S.Z N i ≤ ‖S.Q i x‖+‖S.W N i‖ :=
    (le_div_iff₀ hz).mp ((S.L x).tilt unit hz)
  have size : |(S.L x).station (S.X j)| ≤ ‖S.Q j x‖ := ((S.L x).sizes _).2
  have bound : z N (S.Q j x)-z N (S.L x).p ≤ ‖S.Q j x‖ * |z N (S.L x).u| := by
    change z N ((S.L x).p+_ • (S.L x).u)-_ ≤ _
    rw [map_add,map_smul,smul_eq_mul,add_sub_cancel_left]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right size (abs_nonneg _)))
  linarith only [mul_le_mul_of_nonneg_right bound hz.le,mul_le_mul_of_nonneg_left tilt (norm_nonneg (S.Q j x))]

end
end Voronoi.Anchors
