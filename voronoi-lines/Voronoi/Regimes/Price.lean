import Voronoi.Regimes.Slabs
import Voronoi.Merger.End

/-!
# Charging the selected rows
-/

namespace Voronoi.Regimes

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u v : ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
open Tier
variable {C H L : ℕ}
open Charges

theorem price (b C m : ℕ) (t : Tier.Rate .height 2 v) :
    Tier.Rate .height 2 (fun h => Merger.expense b (Charges.depth h) h C (v h) m) := by
  have g := tape b (.const C) t
  exact (((Rate.const 1).add (g.mul (.const (Iris.cost m)))).mul g).mul (.const _)

end
end Voronoi.Regimes
