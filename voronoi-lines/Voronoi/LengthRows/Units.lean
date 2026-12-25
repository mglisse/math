import Voronoi.LengthRows.Framed

/-!
# Choosing a cap small enough for both comparisons
-/

namespace Voronoi.LengthRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Precision Powers Lengths
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a f g : ℕ → ℕ}
variable {P : Angles (some d)} {χ : Option ℕ}

theorem units (P : Angles (some d)) (h : 0 < δ) :
    ∃ c ε η R, c ≤ δ ∧ Rising.Units P c ε η R 1 ∧ ceiling 6*c ≤ 1 := by
  have pos := zero_lt_one.trans_le (one_le_ceiling 6)
  obtain ⟨c,ε,η,R,pc,z⟩ := PowerBand.units P (lt_min h (one_div_pos.mpr pos))
  exact ⟨c,ε,η,R,pc.trans (min_le_left ..),z,
    (le_div_iff₀' pos).mp (pc.trans (min_le_right ..))⟩

end
end Voronoi.LengthRows
