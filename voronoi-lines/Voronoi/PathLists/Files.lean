import Voronoi.PathLists.Ready

/-!
# Lists of path records with one request per mark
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

def toll (D m F b C h : ℕ) :=
  CellLists.fee (2*FourthGrid.fee D m b h) (2*(FourthGrid.fee D m b h*C)) F

theorem files [Fintype α] [Nonempty (Node f)] (z : Uses I p q r e H)
    (tree : Tree (Node f) F) (ord : Walks w w')
    (card : I.card*2 ≤ 2^h) (size : Fintype.card α ≤ 2^h) (o : 1 ≤ R)
    (pack : Packing (E × ℝ) (64*(8*1+2)^4) D)
    (pk : Packing (E × ℝ) (64*(8*(1*R)+2)^4) m) (pb : 0 < b)
    (test : PathGrid.PathTest H h (D*2) b C R) (s : toll D m F b C h ≤ N) :
    CellLists.Provides I p q e w w' N :=
  CellLists.supply tree ord (fun _ i => (z.left _ i).trans (z.right _ i)) s
    (ready z ord.left card size o pack pk pb test)
    (ready z ord.right card size o pack pk pb test)

end
end Voronoi.PathLists
