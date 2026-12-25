import Voronoi.TravelSpeed.Stability

/-!
# From one chord to a permanent angular scale
-/

namespace Voronoi.TravelSpeed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label}
variable {x y : S.label} {a b : Bool} {T D L A B r u v : ℝ} {Y Z N : R3}
variable {M R p q : ℝ}

theorem normal_scale (p : Base S T i x y) (g : Visit S T i j x) :
    let a := |inner ℝ (S.L y).u (normal S j x)|
    speed S i x y ≤ 3*a ∧ a ≤ 2*speed S i x y := by
  dsimp only
  have t := S.positive_r _ p.mem
  have d := parallel p g
  have z := p.station
  have u := ChordSpeed.upper (S:=S) (i:=i) (x:=x) (y:=y)
  rw [← tangent p.mem,abs_mul,abs_of_pos t] at z u
  have e := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub
    (inner ℝ (S.L y).u (normal S i x)) (inner ℝ (S.L y).u (normal S j x))) t.le
  obtain ⟨l,r⟩ := abs_le.mp (by rw [abs_mul,abs_of_pos t] :
    |S.r i*(|inner ℝ (S.L y).u (normal S i x)| - |inner ℝ (S.L y).u (normal S j x)|)| ≤ _)
  constructor <;> apply le_of_mul_le_mul_left _ t <;>
    linarith only [d,z,u,l,r,e,p.eq,p.pos]

end
end Voronoi.TravelSpeed
