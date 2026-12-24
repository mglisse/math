import Voronoi.Gauge.Lower

/-!
# Two readings control both the width and the motion on a short pair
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

theorem transverse (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : f.R.short i = f.R.short j) (c : Stations.Caps S b) :
    delta f false i j*f.width i ≤
      10*(f.len i*angle f i+(f.len j+dist (f.pos i) (f.pos j))*angle f j) := by
  have t := width (Pointer.cap f mi false c) (Pointer.later_cap mj (Dial.common a false) c)
    (Pointer.scale f mi false) (tied mj a false)
  rw [later_turn,first,Pointer.gap,Pointer.ratio,length mj a,rate_eq mj a,later_q] at t
  exact t

theorem travel (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : f.R.short i = f.R.short j) (g : Bend.Big f j) (e : Bool) :
    dist (point f e i) (point f e j)*angle f j ≤
      4*(f.len i*angle f i+delta f e i j*f.width i+f.len j*angle f j) := by
  have t := move (Pointer.scale f mi e) (tied mj a e) (lower mj a g e)
  rw [later_turn,Pointer.gap,Pointer.ratio,length mj a,rate_eq mj a,later_q] at t
  exact t

theorem rotate (mi : i ∈ S.M) (mj : j ∈ S.M)
    (a : f.R.short i = f.R.short j) (c : Stations.Caps S b) (e : Bool) :
    delta f e i j*f.sigma i ≤ 10*(angle f i+angle f j) := by
  have d : 4*Steering.gap (site f e i) (site f (!e) i) ≤ 1 := by
    rw [Pointer.partner]
    exact (mul_le_mul_of_nonneg_right ((by norm_num : (4:ℝ) ≤ 10^1).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 1 ≤ 300)))
      (f.ps mi).le).trans (Pointer.spur f mi)
  have t := upper (Pointer.cap f mi e c) (Pointer.later_cap mj (Dial.common a e) c) d
  rw [later_turn,Pointer.partner,Pointer.ratio,rate_eq mj a] at t
  exact t

end
end Voronoi.Gauge
