import Voronoi.PathLists.Files

/-!
# Cost of a fixed number of local tests on every path
-/

namespace Voronoi.PathLists

open Finset Exponent Exponent.Count SpatialTree Exponent.Spatial Branches CellLists Timeline
open scoped Classical
noncomputable section

variable {E α ι κ ν : Type} [MetricSpace E] {S : Finset E} {f : Levels S}
variable {I J : Finset ι} {e : ι → α × α} {p q r : ι → Node f} {t : ι → ν}
variable {w w' : Node f → ℕ} {u : κ → Node f} {v : ν → κ}
variable {B : α × α → Finset ν} {ρ : α × α → ν → κ} {a : α × α → ν → Node f}
variable {H : α × α → Node f → Node f → Prop}
variable {b n C D K L h m N F : ℕ} {R : ℝ}

open Tier Ledger

theorem price (D m F : ℕ) {x y z : ℕ → ℕ} (a : Rate .height 0 x) (t : Rate .height 1 y)
    (r : Room z) : Rate .height 1 (fun h => toll D m F (x (z h)) (y (z h)) (z h)) := by
  have b := (FourthGrid.price a D m).input r
  exact CellLists.price ((Rate.const 2).mul b) ((Rate.const 2).mul (b.mul (t.input r))) F

end
end Voronoi.PathLists
