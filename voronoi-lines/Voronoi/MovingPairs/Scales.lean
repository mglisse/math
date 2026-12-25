import Voronoi.MovingPairs.Signs

/-!
# Polynomially many separated scales in the tower height
-/

namespace Voronoi.MovingPairs

open Finset LinearSlice Exponent Nearest LiftedSlice Log.Wall Reach Exponent.Count Short
open scoped Classical
noncomputable section

open Tier Towers

variable {f g : ℕ → ℕ} {n₀ m₀ n m d b : ℕ}

theorem wall_rate (n₀ m : ℕ) :
    Rate .height 0 (fun h => panels n₀ m (Current.rounds h)) :=
  MovingCuts.layer_rate (Options n₀) _

theorem poles_rate (n₀ m : ℕ) :
    Rate .height 0 (fun h => poles n₀ m (Current.rounds h)) :=
  ((Rate.const _).mul (wall_rate n₀ m)).add (.const 1)

theorem slice_rate (n : ℕ) :
    Rate .height 0 (fun h => horizontal n (Current.rounds h)) :=
  ((Rate.const _).mul (MonotoneSlice.need_rate .height (Plan.losses n))).add (.const 1)

theorem length_rate (n₀ n m : ℕ) :
    Rate .height 0 (fun h => length n₀ n m (Current.rounds h)) :=
  (slice_rate n).add ((poles_rate n₀ m).add (.const 1))

theorem stages (n₀ n m : ℕ) :
    Rate .height 0 (fun h => required n₀ n m (Current.rounds h)) :=
  ((Rate.const _).mul (length_rate n₀ n m)).add (.const 1)

end
end Voronoi.MovingPairs
