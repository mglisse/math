import Voronoi.Gauge.Allowance

/-!
# Changing ends and summing the two allowance bounds
-/

namespace Voronoi.Gauge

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

theorem motion (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j)
    (c : Stations.Caps S b) (t : Covers f i j K) (u : Covers f j i L) (e : Bool) :
    allowance f i K + allowance f j L ≤
      10^8*(f.len i+f.len j+dist (point f e i) (point f e j)) := by
  have y := limits mj mi a.symm c u
  rw [dist_comm] at y
  have z : 0 ≤ dist (point f e i) (point f e j) := dist_nonneg
  linarith only [limits mi mj a c t,y,displacement f i j e,f.pl mi,f.pl mj,z]

end
end Voronoi.Gauge
