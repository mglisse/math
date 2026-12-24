import Voronoi.Current.Budgets
import Voronoi.Interleave.Pack

/-!
# Parallel and opposite directions
-/

namespace Voronoi.Current

open Finset Tier Towers
open scoped Classical
noncomputable section

variable {μ : Basis}
variable {d n m k h J b : ℕ} {f g x : ℕ → ℕ} {χ : Option ℕ}

open Exposure.Flow.Iterated

theorem ordered (μ : Basis) (d n : ℕ) :
    Rate μ 0 (fun h => need (method μ) d n (rounds h)) := compare_layers μ _

theorem walls (μ : Basis) (d m : ℕ) :
    Rate μ 0 (fun h => poles (method μ) d m (rounds h)) :=
  ((Rate.const _).mul (alternating_layers μ _)).add (.const 1)

theorem both (μ : Basis) (d n m : ℕ) :
    Rate μ 0 (fun h => length (method μ) d n m (rounds h)) :=
  (((Rate.const _).mul (ordered μ d n)).add (.const 1)).add ((walls μ d m).add (.const 1))

theorem opposite (μ : Basis) (d m : ℕ) :
    Rate μ (extra μ+1) (fun h => sideCost (method μ) d m (rounds h) h) := by
  have t := alternating_cost ((alternating_layers μ (Exposure.Flow.cost d m)).add (.const 1))
  exact (letters (walls μ d m) _).mul (t.add t)

theorem parallel (d n : ℕ) (p : Rate μ 0 f) :
    Rate μ (extra μ+1) (fun h => orderCost (method μ) d n (rounds h) (f h) h) := by
  have t := compare_cost ((ordered μ d n).add (.const 1))
  exact (letters p _).mul (t.add t)

end
end Voronoi.Current
