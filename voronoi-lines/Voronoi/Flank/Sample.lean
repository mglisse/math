import Voronoi.Flank.Sign

/-!
# The far direction and support bounds at a pivot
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

abbrev farLine (f : Model S p) (i : Finset S.label) := S.L (f.R.z i)

theorem view (t : Good f i α K) (e : Bool) :
    View (ball f e t.mem) (farLine f i) (S.d i) (f.height i) α := by
  have x := f.roles.long t.mem e
  refine ⟨S.positive_d _ t.mem,f.ph t.mem,t.pos,Glint.small f t.mem,
    Voronoi.Watch.at_tied t.mem x.left x.right,Glint.upper x,Glint.bound f x,?_,
    Rim.span f e t.mem,?_⟩
  · have g : Steering.gap (Pointer.site f e i) (farLine f i) ≤ 8*f.a i :=
      f.group.near _ t.mem _ x.left _ x.right
    have r : 10^4 * f.a i ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10)
        (by decide : 4 ≤ 300)) (f.pa t.mem).le).trans (f.small t.mem)
    linarith only [g,r,f.pa t.mem]
  change S.r i*α*f.height i ≤ _
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left t.high (S.positive_r _ t.mem).le) (f.ph t.mem).le,
    Glint.measure f t.mem]

def Left (f : Model S p) (e : Bool) (c : Frame R3) (i : Finset S.label) :=
  100*ang f c i*(Steering.gap (Pointer.site f e i) (farLine f i)*S.r i) ≤ S.d i

def Chosen (f : Model S p) (e : Bool) (c : Frame R3) (i j : Finset S.label) :=
  (Left f e c i → 10^9*ang f c j ≤ ang f c i) ∧
  (¬ Left f e c i → 10^9*ang f c i ≤ ang f c j)

end
end Voronoi.Flank
