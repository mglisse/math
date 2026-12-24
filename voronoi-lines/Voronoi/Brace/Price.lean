import Voronoi.Brace.Choice

/-!
# The small outside observation can be used as its own pivot
-/

namespace Voronoi.Brace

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
open Departure Pitch Iris
variable {rep : Finset S.label → Finset S.label} {U₀ : Finset S.label → g.Cell}
variable {Q₁ : Finset S.label → R3} {a : Bool → Finset S.label → Tag g}

theorem exclude (x : Good f i (ang f c i) K) (y : Good f j (ang f c j) L)
    (z : Stations.Caps S b) (w : f.R.atEnd e i = f.R.atEnd e j)
    (l : Flank.Chosen f e c i j) (o : Compared f e i j)
    (h : Wide R (S.r i*ang f c i)) (d : f.len i ≤ 16*R)
    (a : accuracy*(S.r i*ang f c i) ≤ 10^40*allowance f j L)
    (s : dist (Dial.point f e i) (Dial.point f e j) ≤ 10^55*allowance f j L)
    (u : allowance f j L ≤ 10^12*f.len j) : False := by
  have v := Flank.chord x y z w l o (by linarith only [s,u,f.pl y.mem])
  linarith only [h.small (by linarith only [d,f.pl x.mem]) a,d,u,v,f.pl x.mem]

theorem scalar (s : Scene f) (g₀ : Tools p) (mi : i ∈ S.M)
    (v : R ≤ S.d i) (x : Pointer.width f .middle i ≤ α) : Wide R (S.r i*α) :=
  wide s g₀ mi .middle v (by linarith only [x,width_pos f mi .middle])

end
end Voronoi.Brace
