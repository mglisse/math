import Voronoi.Launch.Entrance
import Voronoi.Gate.Goal

/-!
# Polynomial costs for the two local tests
-/

namespace Voronoi.Charges

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u v : ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
open Tier
variable {d : ℕ}

theorem fee (a : Tier.Rate .height d u) : Tier.Rate .height d (fun h => Fine.fee (u h)) := by
  unfold Fine.fee
  repeat' first | assumption | exact Rate.const _ | apply Rate.add | apply Rate.mul

theorem short (a : Tier.Rate .height d u) : Tier.Rate .height d (fun h => Fine.shortCost (u h)) := by
  unfold Fine.shortCost
  repeat' first | assumption | exact Rate.const _ | apply Rate.add | apply Rate.mul

end
end Voronoi.Charges
