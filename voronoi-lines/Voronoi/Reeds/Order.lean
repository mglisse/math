import Voronoi.Reeds.Increase

/-!
# Three steps force angular order to agree with scalar time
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

theorem ordered (x : Change f k j) (y : Change f j i)
    (l : 10^9*ang f c i ≤ ang f c j) (r : 10^9*ang f c j ≤ ang f c k)
    (d : 0 < ang f c j) : False := by
  have a : ang f c k ≤ delta f false k j + ang f c j := Tripod.triangle' ..
  have b : delta f false j i ≤ ang f c j + ang f c i := Tripod.triangle ..
  linarith only [x.high,y.up,y.low,a,b,d,l,r]

theorem strict (mi : i ∈ S.M) (l : Rail.Ahead f .middle b i j) :
    stamp f .middle b i < stamp f .middle b j :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (by norm_num)
    (width_pos f mi .middle))) l

end
end Voronoi.Reeds
