import Voronoi.PathGrid.Count

/-!
# A single exponential overhead independent of the depth of the paths
-/

namespace Voronoi.PathGrid

open Finset Exponent Exponent.Count SpatialTree Exponent.Spatial Branches
open scoped Classical
noncomputable section

variable {E α ι κ β : Type} [MetricSpace E] {S : Finset E} {f : Levels S}
variable [Fintype α] [LinearOrder α] [Fintype ι]
variable {p q : ι → Node f} {g : ι → Finset α} {w : Node f → ℕ}
variable {F : α × α → Node f → Prop} {z : ι → Finset α → β}
variable {C D G K L M n m h k b t : ℕ} {R : ℝ}

open Tier Ledger

theorem room : Room rank := ((Room.const 3).mul .var).add (.const 1)

theorem price (D m t : ℕ) {u v r : ℕ → ℕ} (a : Rate .height 0 u)
    (b : Rate .height 1 v) (c : Rate .height 1 r) :
    Rate .height 1 (fun h => toll D m t (u (rank h)) (v (rank h)) (r h) h) := by
  have x := (FourthGrid.price a D m).input room
  exact TreeBudget.price x (x.mul (b.input room)) (.const _) c

theorem linear : toll D m t b C (L*K) h ≤ (L+1)*toll D m t b C K h :=
  TreeBudget.linear

end
end Voronoi.PathGrid
