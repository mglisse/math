import Voronoi.Pitch.Distance

/-!
# Separation at both ends of a repeated pair
-/

namespace Voronoi.Pitch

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

def Large (f : Model S p) (i : Finset S.label) (K : ℝ) :=
  10^12*f.len i ≤ allowance f i K

theorem separation (x : Good f i (ang f c i) K) (y : Good f j (ang f c j) L)
    (a : f.R.short i = f.R.short j) (z : Stations.Caps S b)
    (l : 10^9*ang f c i ≤ ang f c j) (u : Large f i K) (v : Large f j L) (e : Bool) :
    allowance f i K + allowance f j L ≤ 10^9*dist (Dial.point f e i) (Dial.point f e j) := by
  have t := (turns x y (by linarith only [l,x.pos]) false).1
  apply Gauge.strong x.mem y.mem a z _ _ u v
  · exact x.covers y.mem y.big a (by linarith only [t,l,x.pos])
  exact y.covers x.mem x.big a.symm (by rwa [Dial.flip])

end
end Voronoi.Pitch
