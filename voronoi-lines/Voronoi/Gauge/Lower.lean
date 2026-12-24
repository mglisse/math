import Voronoi.Gauge.Bound
import Voronoi.Notches.Large

/-!
# The two spheres at repeated occurrences of one short pair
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

theorem tied (mj : j ∈ S.M) (a : f.R.short i = f.R.short j) (e : Bool) :
    (later f e mj (Dial.common a e)).Tied (site f (!e) i) := by
  rw [Notches.match_site a (!e)]
  exact Watch.at_tied mj _ (role f mj (!e))

theorem length (mj : j ∈ S.M) (a : f.R.short i = f.R.short j) (e : Bool) :
    (later f e mj (Dial.common a e)).len (site f (!e) i) = f.len j := by
  rw [Notches.match_site a (!e),Watch.Sphere.len,later_q,later,Watch.at_center]
  have z := Pointer.gap f mj e
  rw [Watch.Sphere.len,ball,Watch.at_center] at z
  exact z

theorem rate_eq (mj : j ∈ S.M) (a : f.R.short i = f.R.short j) (e : Bool) :
    Steering.rate (later f e mj (Dial.common a e)) (site f (!e) i) = angle f j := by
  rw [Steering.rate,length mj a]
  rfl

theorem lower (mj : j ∈ S.M) (a : f.R.short i = f.R.short j) (g : Bend.Big f j) (e : Bool) :
    Steering.rate (later f e mj (Dial.common a e)) (site f (!e) i) ≤
      2*|Watch.read (later f e mj (Dial.common a e)).n (site f (!e) i)| := by
  rw [rate_eq mj a,later_pole,Notches.match_site a]
  exact Pointer.lower mj g e

theorem first (f : Model S p) (mi : i ∈ S.M) :
    ‖Watch.perp (site f (!false) i) (ball f false mi).q‖ = f.width i :=
  (Pointer.offset S i (f.R.x i) (f.R.y i)).trans (f.chord mi).first

end
end Voronoi.Gauge
