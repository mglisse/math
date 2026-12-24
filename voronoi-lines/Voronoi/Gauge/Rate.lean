import Voronoi.Gauge.Pair

/-!
# Normalizing the turn by the common direction gap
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

theorem normal_rate (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : f.R.short i = f.R.short j) (c : Stations.Caps S b) (e : Bool) :
    delta f e i j ≤ 10*(normed f i+normed f j) := by
  apply le_of_mul_le_mul_right _ (f.ps mi)
  have t := rotate mi mj a c e
  rw [←Pointer.mul f mi,←Pointer.mul f mj,← Mast.sigma a] at t
  linarith only [t]

theorem displacement (f : Model S p) (i j : Finset S.label) (e : Bool) :
    dist (f.pos i) (f.pos j) ≤ f.len i + dist (point f e i) (point f e j) + f.len j := by
  have x : dist (point f e i) (f.pos i) ≤ f.len i := Scene.end_dist f i e
  have y : dist (point f e j) (f.pos j) ≤ f.len j := Scene.end_dist f j e
  rw [dist_comm] at x
  exact (dist_triangle _ (point f e j) _).trans (add_le_add
    ((dist_triangle _ (point f e i) _).trans (add_le_add x le_rfl)) y)

end
end Voronoi.Gauge
