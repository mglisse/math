import Voronoi.Flank.Sample

/-!
# Reading the far line at any selected observation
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

theorem seen (x : Good f i (ang f c i) K) (y : Good f j (ang f c j) L)
    (z : Stations.Caps S b) (w : f.R.atEnd e i = f.R.atEnd e j) (l : Chosen f e c i j) :
    Sound (S.r i) (S.d i) (ang f c i) (delta f e i j)
      |Voronoi.Watch.read (pole f e j) (farLine f i)| := by
  have t := (view x e).sound (Pointer.cap f x.mem e z) (later_cap y.mem w z)
  rw [later_turn,later_pole] at t
  apply t
  · intro h
    have d := l.1 h
    rw [Dial.flip]
    exact (turns y x (by linarith only [d,y.pos]) e).2
  intro h
  have d := l.2 h
  linarith only [d,(turns x y (by linarith only [d,x.pos]) e).1,x.pos]

theorem limit (x : Good f i (ang f c i) K) (y : Good f j (ang f c j) L)
    (z : Stations.Caps S b) (w : f.R.atEnd e i = f.R.atEnd e j) (l : Chosen f e c i j) :
    S.r j*|Voronoi.Watch.read (pole f e j) (farLine f i)| ≤
      10^97*S.d i+10*dist (Dial.point f e i) (Dial.point f e j) := by
  have a : (Pointer.later f e y.mem w).Safe (farLine f i) :=
    Voronoi.Watch.at_safe y.mem _ _
  have t := (view x e).amount a
  rw [later_turn,later_pole,later_q] at t
  exact t (seen x y z w l)

end
end Voronoi.Flank
