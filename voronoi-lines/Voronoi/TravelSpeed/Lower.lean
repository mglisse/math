import Voronoi.TravelSpeed.Probe

/-!
# Distance lower bound even for a different edge
-/

namespace Voronoi.TravelSpeed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label}
variable {x y : S.label} {a b : Bool} {T D L A B r u v : ℝ} {Y Z N : R3}
variable {M R p q : ℝ}

theorem lower (p : Base S T i x y) (g : Visit S T i j x) (h : Advance S i j x a) :
    S.r j*speed S i x y ≤ 16*‖S.Q j x-S.Q i x‖ := by
  rw [Travel.length]
  have z := mul_le_mul_of_nonneg_left (normal_scale p g).1 (S.positive_r _ g.last).le
  linarith only [z,probe p g h,travel_pos h]

theorem length (t : Travel.Thin S T) (p : Base S T i x y) (q : Out S T i j x y) :
    span S j x y ≤ 4*(S.r j*speed S i x y) := by
  have b := (q.base t).station
  rw [← tangent q.left.last,abs_mul,abs_of_pos (S.positive_r _ q.left.last)] at b
  linarith only [b,mul_le_mul_of_nonneg_left (normal_scale p q.left).2
    (S.positive_r _ q.left.last).le]

theorem speed_bound (t : Travel.Thin S T) (p : Base S T i x y) (q : Out S T i j x y) :
    speed S j x y ≤ 4*speed S i x y := by
  apply le_of_mul_le_mul_left _ (S.positive_r _ q.left.last)
  linarith only [length t p q,(q.base t).eq]

end
end Voronoi.TravelSpeed
