import Voronoi.TravelSpeed.Upper

/-!
# Two edges that share a line have comparable speeds
-/

namespace Voronoi.TravelSpeed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label}
variable {x y : S.label} {a b : Bool} {T D L A B r u v : ℝ} {Y Z N : R3}
variable {M R p q : ℝ}

theorem neighbors {z : S.label} (t : Travel.Thin S T) (p : Base S T i x y) (g : Visit S T i j x) (h : Advance S i j x a)
    (b : Base S T k x z) (q : Out S T k j x z)
    (v : ‖S.Q j x-S.Q i x‖ ≤ 2*span S j x z) :
    speed S i x y ≤ 128*speed S k x z := by
  apply le_of_mul_le_mul_left _ (S.positive_r _ g.last)
  linarith only [lower p g h,v,length t b q]

theorem nearby {z : S.label} (t : Travel.Thin S T)
    (b : Base S T k x z) (q : Out S T k j x z)
    (v : ‖S.Q j x-S.Q i x‖ ≤ 2*span S j x z) :
    ‖S.Q i x-S.Q k x‖ ≤ 16*(S.r j*speed S k x z) := by
  have a := norm_sub_le_norm_sub_add_norm_sub (S.Q i x) (S.Q j x) (S.Q k x)
  rw [norm_sub_rev (S.Q i x) (S.Q j x)] at a
  linarith only [a,v,length t b q,upper t b q]

end
end Voronoi.TravelSpeed
