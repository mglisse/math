import Voronoi.Merger.Stays
import Voronoi.Flank.Opposite
import Voronoi.Tines.Panel

/-!
# Truncating different row scales to a single bounded range
-/

namespace Voronoi.Clip

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
open Pitch
variable {rep : Finset S.label → Finset S.label} {U₀ : Finset S.label → g.Cell}
variable {F₀ G₀ : s.Cell}

/-- Any cell on the path from the representative cell to the bottom
retains the distinguishing information supplied by greedy assignment. -/
structure Piece (s : Scene f) (rep : Finset S.label → Finset S.label)
    (i : Finset S.label) (R : ℝ) (A : s.Cell) : Prop where
  above : s.fine (rep i) ≤ A
  below : A ≤ s.bottom i
  low : R ≤ A.radius
  high : A.radius ≤ 10^108*R

theorem Piece.distinct (d : Merger.Rows s I g U₀ rep) (mi : i ∈ I) (mj : j ∈ I)
    (p : f.R.short i = f.R.short j) (l : Iris.cube g f i ≤ U₀ (rep j))
    (r : Iris.cube g f j ≤ U₀ (rep i)) (x : Piece s rep i R F₀)
    (y : Piece s rep j R F₀) : rep i = rep j := by
  by_contra v
  rcases d.exclude mi mj p l r v with h|h
  · exact h.2 (x.above.trans y.below)
  exact h.2 (y.above.trans x.below)

theorem Piece.near (x : Piece s rep i R F₀) (m : i ∈ S.M) :
    dist F₀.center (f.pos i) ≤ 2*F₀.radius :=
  s.near m (x.below.trans (s.chain m).1)

end
end Voronoi.Clip
