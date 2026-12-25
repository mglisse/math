import Voronoi.MotionBound.Motion
import Voronoi.Current.Exact

/-!
# The number of observations is polynomial in the tower height
-/

namespace Voronoi.MotionBound

open Finset Tier Towers
open scoped Classical
noncomputable section

variable {d n m k n₀ m₀ h J b : ℕ} {f g : ℕ → ℕ} {χ : Option ℕ}

open Exposure.Flow.Single
open MovingPairs (Options)

theorem panel_count (n₀ d m : ℕ) :
    Rate .height 0 (fun h => panels n₀ d m (Current.rounds h)) :=
  MovingCuts.layer_rate (Options n₀) _

theorem poles_count (n₀ d m : ℕ) :
    Rate .height 0 (fun h => poles n₀ d m (Current.rounds h)) :=
  ((Rate.const _).mul (panel_count n₀ d m)).add (.const 1)

theorem both (n₀ d n m : ℕ) :
    Rate .height 0 (fun h => length n₀ d n m (Current.rounds h)) :=
  (MonotoneSlice.steps d n).add ((poles_count n₀ d m).add (.const 1))

theorem count (n₀ d n m : ℕ) :
    Rate .height 0 (fun h => required n₀ d n m (Current.rounds h)) :=
  ((Rate.const _).mul (both n₀ d n m)).add (.const 1)

end
end Voronoi.MotionBound
