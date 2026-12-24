import Voronoi.Launch.Offer

/-!
# Coarse paths and the cost of the horizon test
-/

namespace Voronoi.Launch

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
variable {s : ∀ h, Climb.Setup p (V h)}

theorem Controlled.count (a : Controlled s D) (v : Current.Profile .height V) :
    Tier.Rate .height 1 (fun h => Ramp.count (s h) D) :=
  (Routes.strips (.const D) (((Rate.const 3).mul (rows v a.steps)).add (.const 1))).add (.const 2)

theorem Controlled.expense (a : Controlled s D) (v : Current.Profile .height V) :
    Tier.Rate .height 2 (fun h => Depot.expense (Ramp.count (s h) D) h (Powers.cost (V h) (s h).steps (s h).fee h)) :=
  Rates.expense (a.count v) (cost v a.steps a.fee)

end
end Voronoi.Launch
