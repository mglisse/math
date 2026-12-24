import Voronoi.Charges.Fees

/-!
# Initial costs per fine cell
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

theorem volume (a : Tier.Rate .height d u) : Tier.Rate .height d (fun h => Depot.volume (u h)) :=
  ((a.mul (.const 2)).add (a.mul (.const 2))).add (.const 1)

theorem early (a : Tier.Rate .height d u) : Tier.Rate .height d (fun h => Fine.expense (u h)) := by
  have x := fee a
  have y := short a
  have z := volume a
  unfold Fine.expense Fine.before Depot.initial
  repeat' first | assumption | exact Rate.const _ | apply Rate.add | apply Rate.mul

end
end Voronoi.Charges
