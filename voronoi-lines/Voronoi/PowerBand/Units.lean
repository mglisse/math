import Voronoi.TopPins.Paths
import Voronoi.Powers.Count
import Voronoi.SquareBand.Square
import Voronoi.PathScales.Bills

/-!
# Choosing the direction cap for the local graph test
-/

namespace Voronoi.PowerBand

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Precision Powers
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a f g : ℕ → ℕ}
variable {P : Angles (some d)} {χ : Option ℕ}

/-- The extra aperture constraint can be imposed when picking the
ordinary constants for pressure comparisons. -/
theorem units (P : Angles (some d)) (h : 0 < δ) :
    ∃ c ε η R, c ≤ δ ∧ Rising.Units P c ε η R 1 := by
  let K := max 1 (1/(Rising.base P*δ))
  have g : 1 ≤ K := le_max_left ..
  obtain ⟨c,ε,η,R,p⟩ := Rising.units P g
  have b := Rising.positive P
  have y : 1 ≤ Rising.base P*δ*K := (div_le_iff₀' (by positivity)).mp
    (show 1/(Rising.base P*δ) ≤ K from le_max_right ..)
  have pk := zero_lt_one.trans_le g
  refine ⟨c,ε,η,R,?_,p.toSetup,le_rfl,p.low,g.trans p.banded,p.large,p.narrow,?_⟩
  · apply le_of_mul_le_mul_left _ (mul_pos b pk)
    linarith only [p.room,y]
  have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g b.le) p.pos.le
  exact z.trans p.room

end
end Voronoi.PowerBand
