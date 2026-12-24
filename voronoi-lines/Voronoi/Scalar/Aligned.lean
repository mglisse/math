import Voronoi.Scalar.Gap
import Voronoi.Mast.Base

/-!
# Controlling a turn on the physical short pair
-/

namespace Voronoi.Scalar

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}

theorem short_arc (mi : i ∈ S.M) (mj : j ∈ S.M) (r : f.R.short i = f.R.short j) :
    delta f false i j ≤ 16*(normed f i + normed f j) := by
  apply le_of_mul_le_mul_left _ (mul_pos (S.positive_r _ mi) (S.positive_r _ mj))
  apply (Mast.angle mi mj r).trans_eq
  unfold normed
  field_simp [(S.positive_r _ mi).ne',(S.positive_r _ mj).ne']

theorem short_low (mi : i ∈ S.M) (mj : j ∈ S.M) (r : f.R.short i = f.R.short j)
    (x : Uses f .low i) (y : Uses f .low j) (e) :
    delta f e i j ≤ 2*(width f .low i + width f .low j) := by
  have a : dist (pole f false i) (pole f false j) ≤ 16*(normed f i + normed f j) := by
    rw [dist_eq_norm]
    exact short_arc mi mj r
  rw [delta,←dist_eq_norm]
  linarith only [dist_triangle (pole f e i) (pole f false i) (pole f e j),
    dist_triangle_right (pole f false i) (pole f e j) (pole f false j),
    a,room_low mi x,room_low mj y,exchange f (by decide : Zone.low ≠ .stable) mi e,
    exchange f (by decide : Zone.low ≠ .stable) mj e,width_pos f mi .low,width_pos f mj .low]

theorem step_bound (f : Model S p) (e) (b : Frame R3) (i j) :
    |step f e b i j| ≤ delta f e i j := by
  rw [step,delta,norm_sub_rev]
  exact Steering.step_le ..

end
end Voronoi.Scalar
