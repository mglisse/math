import Voronoi.Charges.Early

/-!
# Cost of grouping and splitting cells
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

open Gate

theorem split_bound (a : Tier.Rate .height d u) (b : Tier.Rate .height d v) :
    Tier.Rate .height d (fun h => split (u h) (v h)) := by
  have x := (a.add (.const 1)).mul (short a)
  have f := fee a
  unfold split Revisits.smaller Revisits.charge
  repeat' first | assumption | exact Rate.const _ | apply Rate.add | apply Rate.mul

theorem cost_bound (a : Tier.Rate .height d u) (b : Tier.Rate .height d v) :
    Tier.Rate .height d (fun h => cost (u h) (v h)) := by
  have h := (early a).add ((volume a).mul (split_bound a b))
  unfold cost Depot.extra Double.setup
  repeat' first | assumption | exact Rate.const _ | apply Rate.add | apply Rate.mul

end
end Voronoi.Charges
