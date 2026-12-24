import Voronoi.Current.Rounds
import Voronoi.Interleave.Cost
import Voronoi.Alternation.Plane

/-!
# The two budgets for the ordered graphs
-/

namespace Voronoi.Current

open Finset Tier Towers
open scoped Classical
noncomputable section

variable {μ : Basis}
variable {d n m k h J b : ℕ} {f g x : ℕ → ℕ} {χ : Option ℕ}

theorem compare_layers (μ : Basis) (k : ℕ) :
    Rate μ 0 (fun h => Interleave.layers (method μ) k (rounds h)) := by
  have a := (Rate.const 3).mul (size μ)
  have t := layers (a.mul (a.mul (.const k)))
  exact (Rate.const _).mul (((Rate.const 2).mul t).add (.const 1))

theorem alternating_layers (μ : Basis) (k : ℕ) :
    Rate μ 0 (fun h => Alternation.layers (method μ) k (rounds h)) := by
  have a : Rate μ 0 (fun h => Alternation.mistakes (method μ) k (rounds h)) :=
    ((Rate.const 5).mul ((((Rate.const 9).mul (size μ)).add (.const 1)).pow 4)).mul (.const k)
  have t : Rate μ 0 (fun h => Alternation.demand (method μ) (Alternation.mistakes (method μ) k (rounds h)) (rounds h)) :=
    ((Rate.const _).mul ((layers a).add a)).add a
  exact (Rate.const 36).mul ((Rate.const 36).mul (t.add (.const 1)))

theorem compare_cost (p : Rate μ 0 f) :
    Rate μ (extra μ+1) (fun h => Interleave.cost (method μ) (f h) (rounds h) h) := by
  have a : Rate μ (extra μ+1) (fun h => Interleave.price (method μ) (f h) (rounds h) h) :=
    ((letters p 2).mul (.const _)).mul (charge p)
  exact (Rate.const 2).mul (expand p (expand p a))

theorem alternating_cost (p : Rate μ 0 f) :
    Rate μ (extra μ+1) (fun h => Alternation.cost (method μ) (f h) (rounds h) h) := by
  have a : Rate μ (extra μ+1) (fun h => Alternation.expense (method μ) (f h) (rounds h) h) :=
    ((letters p 2).mul (.const _)).mul ((Rate.const 1).add (charge p))
  exact (Rate.const 2).mul (expand p (expand p a))

end
end Voronoi.Current
