import Voronoi.Flank.Turn

/-!
# One far line bounds chords of the test graph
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

theorem radius (f : Model S p) (m : i ∈ S.M) : S.r i*angle f i = f.len i :=
  mul_div_cancel₀ _ (S.positive_r _ m).ne'

theorem chord (x : Good f i (ang f c i) K) (y : Good f j (ang f c j) L)
    (z : Stations.Caps S b) (w : f.R.atEnd e i = f.R.atEnd e j) (l : Chosen f e c i j)
    (o : Compared f e i j)
    (s : dist (Dial.point f e i) (Dial.point f e j) ≤ 10^80*f.len j) :
    f.len j ≤ 10^105*f.len i := by
  rw [←radius f y.mem,←radius f x.mem]
  apply far (seen x y z w l) (S.positive_d _ x.mem) (S.positive_r _ x.mem) (ap f x.mem)
    (f.ps x.mem).le x.near o (S.positive_r _ y.mem) (ap f y.mem) _ _ (limit x y z w l)
  · rw [radius f x.mem]
    exact compressed f x.mem
  rw [radius f y.mem]
  exact s

theorem bounded (x : Good f i (ang f c i) K) (y : Good f j (ang f c j) L)
    (z : Stations.Caps S b) (w : f.R.atEnd e i = f.R.atEnd e j) (l : Chosen f e c i j)
    (o : Compared f e i j)
    (s : dist (Dial.point f e i) (Dial.point f e j) ≤ 10^80*f.len j) :
    10^15*f.len j ≤ S.d i := by
  linarith only [chord x y z w l o s,compressed f x.mem]

end
end Voronoi.Flank
