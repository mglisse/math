import Voronoi.FourthGrid.Budget

/-!
# Single exponential cost for prescribed traversals
-/

namespace Voronoi.FourthGrid

open Finset Exponent.Spatial Exponent.Count Endpoint LocalRings Towers Tier
open scoped Classical
noncomputable section

variable {E α ι Z β : Type} [MetricSpace E] {S : Finset E}
variable {a c G K : ℝ} {D L b C h m : ℕ} {x y : E}
variable {A : α × α → Finset ι} {p : α → ι → E}

open Ledger

theorem price {f : ℕ → ℕ} (a : Rate .height 0 f) (D m : ℕ) :
    Rate .height 1 (fun h => fee D m (f h) h) :=
  LocalCosts.factor (Rate.const D) (Tier.required (Rate.const m) a) ((Room.const 3).mul .var)

end
end Voronoi.FourthGrid
