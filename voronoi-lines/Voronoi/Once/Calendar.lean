import Voronoi.Once.Route

/-!
# Prices for spatial traversals

The estimate for named repetitions uses the same price as the
ordinary estimate. The extra unit ensures a positive rounding budget.
-/

namespace Voronoi.Once

open Agreement Tickets
noncomputable section

variable {r : ℕ} {u : ℕ → ℕ}

theorem cells_bound (r b : ℕ) : Bound r (cells b) :=
  (Bound.const 16).mul ((Recursive.price r b).add (.const 1))

theorem load_bound (b : ℕ) (a : Bound r u) :
    Bound r (fun h => load b h (u h)) :=
  (Bound.const 8).mul (((Bound.const 4).mul
    (((Recursive.price r b).add (.const 1)).mul a)).add (.const 4))

theorem toll (r b : ℕ) : Bound r (Tickets.toll b) :=
  (Bound.const 2).mul ((cells_bound r b).add (.const 1))

theorem lanes (r b F : ℕ) : Bound r (fun h => Lanes.toll b h F) :=
  ((toll r b).mul (.const 4)).mul (.const _)

theorem expense (b : ℕ) (a : Bound r u) : Bound r (fun h => Depot.expense b h (u h)) :=
  (toll r b).add (load_bound b a)

theorem ticket (m F : ℕ) (a : Bound r u) : Bound r (fun h => Double.ticket m F h (u h)) :=
  (lanes r _ F).add (load_bound _ a)

end
end Voronoi.Once
