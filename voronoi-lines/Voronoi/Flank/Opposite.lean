import Voronoi.Flank.Same

/-!
# The small-allowance case for a neighboring row
-/

namespace Voronoi.Flank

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

theorem exclude (x : Good f i (ang f c i) K) (y : Good f j (ang f c j) L)
    (z : Stations.Caps S b) (w : f.R.atEnd e i = f.R.atEnd e j) (l : Chosen f e c i j)
    (o : Compared f e i j)
    (s : dist (Dial.point f e i) (Dial.point f e j) ≤ 10^55*allowance f j L)
    (t : S.d i ≤ allowance f j L) (u : allowance f j L ≤ 10^12*f.len j) : False := by
  have v := bounded x y z w l o (by linarith only [s,u,f.pl y.mem])
  linarith only [v,t,u,f.pl y.mem]

end
end Voronoi.Flank
