import Voronoi.Anchors.Divide
import Voronoi.Orders.Space.Append

/-!
# Consecutive blocks in a traversal of the larger-scale cells
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Exponent.Spatial Log
open scoped Classical
noncomputable section

open Voronoi.Orders.Space

variable {E ι : Type} [MetricSpace E] [LinearOrder ι]
variable {S : Finset E} {T U : Finset ι} {V W : ι → Finset E}
variable {f : Grid S} {r : E → ℕ} {a b k n t u D : ℕ} {K R : ℝ}

def boxes (f : Grid S) : Partitions S E where
  point := f.point
  first := fun x _ y _ h => by simpa only [f.first] using h
  next := fun t x _ y _ => f.next t x y
  root := f.root

abbrev Ranks (f : Grid S) (n : ℕ) (r : E → ℕ) := Compatible (boxes f) n r

theorem order (f : Grid S) : ∃ r, Ranks f 0 r :=
  (boxes f).ranks

end
end Voronoi.Anchors
