import Voronoi.Once.Bound
import Voronoi.Double.Marks

/-!
# Propagating the cost of spatial grouping

Each return to a larger set of marks uses the estimate for the
retained marks linearly. All the multipliers are polynomials in the
common price for the local tests. In particular only the choice of
origins contributes the ratio between the binary length of the
height and the next binary length.
-/

namespace Voronoi.Once

open Agreement
noncomputable section

variable {r : ℕ} {u v : ℕ → ℕ}

theorem fee (a : Bound r u) : Bound r (fun h => Fine.fee (u h)) := by
  unfold Fine.fee
  repeat' first | assumption | exact Bound.const _ | apply Bound.add | apply Bound.mul

theorem short (a : Bound r u) : Bound r (fun h => Fine.shortCost (u h)) := by
  unfold Fine.shortCost
  repeat' first | assumption | exact Bound.const _ | apply Bound.add | apply Bound.mul

theorem angular (a : Bound r u) : Bound r (fun h => Sight.expense (u h)) := by
  have b := fee a
  unfold Sight.expense Sight.cap Sight.firstCost
  repeat' first | assumption | exact Bound.const _ | apply Bound.add | apply Bound.mul

theorem origin (a : Bound r u) : Cost r (fun h => Sight.cost h (u h)) := by
  have b := (angular a).mul a
  exact ((Cost.origin r).mul (b.add ((Bound.const 2).mul (a.add b)))).scale 3

theorem charge (a : Bound r u) (b : Cost r v) :
    Cost r (fun h => Revisits.charge (u h) (v h)) :=
  b.add ((((Cost.basic (.const 1)).add b).scale 3).mul (fee a))

theorem return_large (a : Bound r u) (b : Cost r v) :
    Cost r (fun h => Revisits.larger (u h) (v h)) := by
  have x := (Bound.const 2).mul a
  have y := (((Bound.const 2).mul x).add (.const 1)).add (.const 1)
  apply charge a
  exact (Cost.basic (y.mul ((Bound.const 3).mul (a.add a)))).add
    (b.left ((Bound.const 2).add ((Bound.const 3).mul x)))

theorem return_small (a : Bound r u) (b : Cost r v) :
    Cost r (fun h => Revisits.smaller (u h) (v h)) := by
  have x := (a.add (.const 1)).mul (short a)
  exact (charge a (.basic x)).add (b.left (x.add (.const 1)))

theorem volume (a : Bound r u) : Bound r (fun h => Depot.volume (u h)) :=
  ((a.mul (.const 2)).add (a.mul (.const 2))).add (.const 1)

theorem early (a : Bound r u) : Bound r (fun h => Fine.expense (u h)) := by
  have x := fee a
  have y := short a
  have z := volume a
  unfold Fine.expense Fine.before Depot.initial
  repeat' first | assumption | exact Bound.const _ | apply Bound.add | apply Bound.mul

theorem late (a : Bound r u) : Cost r (fun h => Double.late h (u h)) := by
  have b := origin a
  have c := ((return_large a b).add (return_small a b)).mul a
  exact (Cost.basic (early a)).add (c.left (volume a))

theorem restore (a : Bound r u) (b : Cost r v) :
    Cost r (fun h => Depot.extra (u h) (v h)) := by
  have x := a.mul (.const 2)
  have y := Cost.basic ((Bound.const 2).mul (x.add x))
  have d := Cost.basic (x.mul (.const 2))
  have c := (Bound.const 3).mul (((Bound.const 0).add a).add a)
  exact (((((b.mul a).add y).add y).mul c).add (((b.add d).add d).mul a)).add b

theorem rate (a : Bound r u) : Cost r (fun h => Double.rate h (u h)) := by
  have h : Bound r (fun h => Double.setup (u h)) := by
    unfold Double.setup
    repeat' first | assumption | exact Bound.const _ | apply Bound.add | apply Bound.mul
  exact (Cost.basic h).add ((restore a (late a)).left a)

end
end Voronoi.Once
