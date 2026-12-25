import Voronoi.MotionBound.Number

/-!
# One exponential in a polynomial of the tower height for the graph cost
-/

namespace Voronoi.MotionBound

open Finset Tier Towers
open scoped Classical
noncomputable section

variable {d n m k n₀ m₀ h J b : ℕ} {f g : ℕ → ℕ} {χ : Option ℕ}

open Exposure.Flow.Single
open MovingPairs (Options)

theorem opposite (n₀ m₀ d m : ℕ) :
    Rate .height 1 (fun h => sideCost n₀ m₀ d m (Current.rounds h)) := by
  have t := MovingCuts.cost_rate (Options n₀) (Exposure.Flow.cost d m) m₀
    ((panel_count n₀ d m).add (.const 1))
  exact ((poles_count n₀ d m).exp _).mul (t.add t)

theorem combined (n₀ m₀ d n m k : ℕ) :
    Rate .height 1 (fun h => bill n₀ m₀ d n m k (Current.rounds h)) :=
  (Rate.const _).mul ((MonotoneSlice.parallel d n (both n₀ d n m)).add
    (opposite n₀ m₀ d m))

theorem total (n₀ m₀ d n m k : ℕ) (u : Rate .height 0 f) :
    Rate .height 1 (fun h => budget n₀ m₀ d n m k (Current.rounds h) (f h)) :=
  (Rate.const 16).mul ((u.exp _).mul (combined n₀ m₀ d n m k))

end
end Voronoi.MotionBound
