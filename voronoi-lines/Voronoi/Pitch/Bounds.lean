import Voronoi.Gauge.Strong
import Voronoi.Tripod.Turns

/-!
# Common angular and allowance estimates on a short pair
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

structure Good (f : Model S p) (i : Finset S.label) (α K : ℝ) : Prop where
  mem : i ∈ S.M
  big : Bend.Big f i
  low : 10^16*angle f i ≤ α
  high : α ≤ 10^90*theta f i
  near : f.sigma i*α ≤ 40*angle f i
  fit : angle f i ≤ 6*(K*α)
  enough : f.sigma i ≤ K

theorem Good.pos (x : Good f i α K) : 0 < α :=
  (mul_pos (by norm_num) (ap f x.mem)).trans_le x.low

theorem Good.scale (x : Good f i α K) : 0 < K :=
  (f.ps x.mem).trans_le x.enough

theorem Good.chord (x : Good f i α K) : f.len i ≤ allowance f i K :=
  le_add_of_nonneg_right (div_nonneg (nw f x.mem) x.scale.le)

theorem Good.cost (x : Good f i α K) : 0 < allowance f i K :=
  (f.pl x.mem).trans_le x.chord

theorem Good.large (x : Good f i α K) : 10^16*f.len i ≤ S.r i*α := by
  have t := x.low
  rw [Pointer.angle,←mul_div_assoc,div_le_iff₀ (S.positive_r _ x.mem),mul_comm α] at t
  exact t

theorem diff (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j)
    (g : Bend.Big f j) (e : Bool) :
    angle f j ≤ 2*(angle f i+delta f e i j*f.sigma i) := by
  have t := (abs_abs_sub_abs_le (reading f e j) (reading f e i)).trans
    (Notches.change mi mj a e)
  linarith only [(abs_le.mp t).2,Pointer.upper f mi e,Pointer.lower mj g e]

end
end Voronoi.Pitch
