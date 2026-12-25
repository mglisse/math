import Voronoi.Travel.Advance

/-!
# A diameter lower bound forces a normal change
-/

namespace Voronoi.ShortTurns

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Travel
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}

/-- Small change of the shared normal would give a large lower bound
for the inner product in the support inequality at the other sphere. -/
theorem pressure (a : i ∈ S.M) (b : x ∈ i) (h : Arm S i x y) (d : 1 ≤ S.d i)
    (close : 1000*S.r i*‖normal S i x-normal S j x‖ ≤ 1) :
    1 ≤ 10*S.r i*inner ℝ (normal S j x) (S.Q i y-S.Q i x) := by
  let Y := S.Q i y-S.Q i x
  have v : 1/2 ≤ ‖Y‖ := by unfold Y; linarith only [h.big,d]
  have r := S.positive_r _ a
  have u := mul_le_mul_of_nonneg_left (real_inner_le_norm (normal S i x-normal S j x) Y) r.le
  rw [inner_sub_left] at u
  have e := mul_le_mul_of_nonneg_right close (norm_nonneg Y)
  unfold Y at *
  linarith only [e,u,v,sq_nonneg (‖S.Q i y-S.Q i x‖-1/2),Breadth.chord a b h.mem]

end
end Voronoi.ShortTurns
