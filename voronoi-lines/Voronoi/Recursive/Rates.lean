import Voronoi.Recursive.Paired

/-!
# Growth of the local counting constant
-/

namespace Voronoi.Recursive

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {k n C D t s r L d h b m R : ℕ} {x y : α} {i j l : ι}
variable {a : Bool} {e : α × α} {U : Finset (α × α)}
variable {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {E : Type} [MetricSpace E] {p : α → ι → E} {g : Grid p}
variable {K : ℝ} {M : Finset ℕ} {u j₀ : ℕ}

open Agreement

open Rounding Agreement.Bound

/-- Apply the endpoint theorem at the same logarithmic depth as
the cost of an annular graph. -/
theorem cost (D b : ℕ) {f : ℕ → ℕ} (a : Bound r f) :
    Bound r (fun h => cliqueCost D b r (f h) (3*h)) := by
  have z : Bound r (fun h => factor D b (r+1) (3*h) (3*h)) :=
    (spatial_price D b r).input ((const 3).mul Bound.var)
  have x : Bound r (fun h => scale (factor D b (r+1) (3*h) (3*h)*f h)) :=
    ((const 4).mul (z.mul a)).add (const 4)
  have y := (const 3).mul ((const 2).mul ((const (D*2*2)).mul ((const 4).mul x)))
  exact ((const 16).mul z).mul ((y.add (const 1)).pow 2)

end
end Voronoi.Recursive
