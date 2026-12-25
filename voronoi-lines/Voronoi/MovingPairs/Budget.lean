import Voronoi.MovingPairs.Price

/-!
# Choosing the number of layers before the input intervals
-/

namespace Voronoi.MovingPairs

open Finset LinearSlice Exponent Nearest LiftedSlice Log.Wall Reach Exponent.Count Short
open scoped Classical
noncomputable section

open Tier Towers

variable {f g : ℕ → ℕ} {n₀ m₀ n m d b : ℕ}

def depth (N : ℕ) := Current.rounds (N^4)

def steps (n₀ n m N : ℕ) := required n₀ n m (depth N)

def penalty (n₀ m₀ n m d N : ℕ) :=
  Orders.density (price n₀ m₀ n m d (depth N) (steps n₀ n m N))

theorem enough (N : ℕ) : 2^(N^4) ≤ tower (depth N) := MonotoneSlice.tower_cap _

theorem steps_rate (n₀ n m : ℕ) : Rate .height 0 (steps n₀ n m) :=
  (stages n₀ n m).input (Room.var.power (.const 4))

theorem penalty_rate (n₀ m₀ n m d : ℕ) : Rate .height 1 (penalty n₀ m₀ n m d) := by
  have t := (price_rate n₀ m₀ n m d (stages n₀ n m)).input (Room.var.power (.const 4))
  exact (Rate.const 2).mul (t.mul (.const _))

end
end Voronoi.MovingPairs
