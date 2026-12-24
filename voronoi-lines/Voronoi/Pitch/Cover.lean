import Voronoi.Pitch.Stable

/-!
# A single reading suffices for the transverse estimate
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

theorem Good.covers (x : Good f i α K) (mj : j ∈ S.M) (z : Bend.Big f j)
    (a : f.R.short i = f.R.short j) (t : α ≤ 2*delta f false i j) :
    Gauge.Covers f i j K := by
  have v := mul_le_mul_of_nonneg_right t x.scale.le
  have w := mul_le_mul_of_nonneg_left x.enough (Dial.nonneg f false i j)
  refine ⟨x.scale,?_,?_⟩
  · linarith only [v,x.fit,ap f x.mem]
  linarith only [v,w,x.fit,ap f x.mem,diff x.mem mj a z false]

theorem Good.limit (x : Good f i α K) (mj : j ∈ S.M) (z : Bend.Big f j)
    (a : f.R.short i = f.R.short j) (c : Stations.Caps S b) (t : α ≤ 2*delta f false i j) :
    allowance f i K ≤ 10^7*(f.len i+f.len j+dist (f.pos i) (f.pos j)) :=
  Gauge.limits x.mem mj a c (x.covers mj z a t)

theorem Good.inside (x : Good f i (ang f c i) K) (mj : j ∈ S.M) (z : Bend.Big f j)
    (a : f.R.short i = f.R.short j) (u : Stations.Caps S b)
    (t : 2*ang f c j ≤ ang f c i) :
    allowance f i K ≤ 10^7*(f.len i+f.len j+dist (f.pos i) (f.pos j)) := by
  apply x.limit mj z a u
  have w : ang f c i ≤ delta f false i j + ang f c j := Tripod.triangle' ..
  linarith only [t,w]

end
end Voronoi.Pitch
