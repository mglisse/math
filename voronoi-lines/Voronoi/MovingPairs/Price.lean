import Voronoi.MovingPairs.Scales

/-!
# A single exponential bound on density
-/

namespace Voronoi.MovingPairs

open Finset LinearSlice Exponent Nearest LiftedSlice Log.Wall Reach Exponent.Count Short
open scoped Classical
noncomputable section

open Tier Towers

variable {f g : ℕ → ℕ} {n₀ m₀ n m d b : ℕ}

theorem wall_cost (n₀ m₀ m : ℕ) :
    Rate .height 1 (fun h => sideCost n₀ m₀ m (Current.rounds h)) := by
  have t := MovingCuts.cost_rate (Options n₀) (Log.loss m) m₀
    ((wall_rate n₀ m).add (.const 1))
  exact ((poles_rate n₀ m).exp _).mul (t.add t)

theorem slice_cost (n : ℕ) (u : Rate .height 0 f) :
    Rate .height 1 (fun h => orderCost n (Current.rounds h) (f h)) :=
  (u.exp _).mul (MonotoneSlice.fee_rate (Plan.losses n)
    ((MonotoneSlice.need_rate .height (Plan.losses n)).add (.const 1)))

theorem bill_cost (n₀ m₀ n m d : ℕ) :
    Rate .height 1 (fun h => bill n₀ m₀ n m d (Current.rounds h)) :=
  (Rate.const _).mul ((slice_cost n (length_rate n₀ n m)).add (wall_cost n₀ m₀ m))

theorem price_rate (n₀ m₀ n m d : ℕ) (u : Rate .height 0 f) :
    Rate .height 1 (fun h => price n₀ m₀ n m d (Current.rounds h) (f h)) :=
  (u.exp _).mul (bill_cost n₀ m₀ n m d)

end
end Voronoi.MovingPairs
