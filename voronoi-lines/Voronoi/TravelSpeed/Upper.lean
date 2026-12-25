import Voronoi.TravelSpeed.Lower

/-!
# Two-sided bounds on the traveled distances
-/

namespace Voronoi.TravelSpeed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label}
variable {x y : S.label} {a b : Bool} {T D L A B r u v : ℝ} {Y Z N : R3}
variable {M R p q : ℝ}

theorem upper (t : Travel.Thin S T) (p : Base S T i x y) (q : Out S T i j x y) :
    ‖S.Q j x-S.Q i x‖ ≤ 8*(S.r j*speed S i x y) := by
  rw [Travel.length]
  linarith only [length t p q,q.grew t,q.bound t,abs_nonneg (step S i j y),
    S.positive_d _ q.left.first]

theorem distance (t : Travel.Thin S T) (p : Base S T i x y) (q : Out S T i j x y) :
    S.r j*speed S i x y ≤ 16*‖S.Q j x-S.Q i x‖ ∧
    ‖S.Q j x-S.Q i x‖ ≤ 8*(S.r j*speed S i x y) := by
  obtain ⟨_,_,_,g,_⟩ := q.travel
  exact ⟨lower p q.left g,upper t p q⟩

theorem ordered (t : Travel.Thin S T) (p : Base S T i x y) (q : Out S T i j x y) :
    speed S i x y ≤ 32*speed S j x y := by
  apply le_of_mul_le_mul_left _ (S.positive_r _ q.left.last)
  have w := (distance t p q).1
  rw [Travel.length] at w
  linarith only [w,q.bound t,(q.base t).eq,q.grew t,abs_nonneg (step S i j y),
    S.positive_d _ q.left.first]

end
end Voronoi.TravelSpeed
