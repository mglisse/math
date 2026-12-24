import Voronoi.Flank.Opposite
import Voronoi.Hinge.Chart
import Voronoi.Tines.Counting

/-!
# The larger allowance on a repeated pair must be proportional to its chord
-/

namespace Voronoi.Reeds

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
variable {q₂ : Finset S.label → ℕ} {S₀ : Finset S.label → ℝ}

theorem amount (f : Model S p) (mj : j ∈ S.M) :
    (basic f j - f.len j)*angle f j = f.width j*normed f j := by
  rw [basic,Pointer.allowance,add_sub_cancel_left,←Pointer.mul f mj,←mul_assoc,
    div_mul_cancel₀ _ (f.ps mj).ne']

theorem small (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j)
    (x : Stations.Caps S b) (t : 10^4*angle f i ≤ angle f j)
    (y : normed f j ≤ 3*delta f false i j) (v : basic f i ≤ basic f j) :
    basic f j ≤ 100*f.len j := by
  have g : (basic f j-f.len j)*angle f j ≤
      30*(f.len j*angle f j + (f.len i+dist (f.pos j) (f.pos i))*angle f i) := by
    rw [amount f mj]
    have w := Gauge.transverse mj mi a.symm x
    rw [Dial.flip] at w
    linarith only [mul_le_mul_of_nonneg_left y (nw f mj),w]
  have z : dist (f.pos j) (f.pos i) ≤ 3*(basic f j+basic f i) := Slabs.motion mi mj a false
  have l : f.len i + dist (f.pos j) (f.pos i) ≤ 7*basic f j := by
    linarith only [z,v,Pointer.room f mi]
  apply le_of_mul_le_mul_right _ (ap f mj)
  linarith only [g,mul_le_mul_of_nonneg_right l (ap f mi).le,
    mul_le_mul_of_nonneg_left t (Pointer.positive f mj).le,
    mul_pos (Pointer.positive f mj) (ap f mj)]

end
end Voronoi.Reeds
