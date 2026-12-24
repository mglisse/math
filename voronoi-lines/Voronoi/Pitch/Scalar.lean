import Voronoi.Pitch.Contact

/-!
# Estimating the turn by the scalar reading on its own row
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

structure ScalarRange (f : Model S p) (i : Finset S.label) (α : ℝ) : Prop where
  left : normed f i ≤ 6*α
  right : α ≤ 40*normed f i

theorem scalar (mi : i ∈ S.M) (z : Uses f .middle i) (t : ScalarRange f i α) :
    Good f i α (f.sigma i) := by
  refine ⟨mi,z.1,?_,?_,?_,?_,le_rfl⟩
  · linarith only [t.left,smaller f mi,ap f mi]
  · have u := div_le_div_of_nonneg_right z.2 (S.positive_r _ mi).le
    rw [mul_div_assoc] at u
    change normed f i ≤ Batch.cutoff*theta f i at u
    unfold Batch.cutoff at u
    linarith only [t.right,u,tp f mi]
  · linarith only [mul_le_mul_of_nonneg_left t.right (f.ps mi).le,Pointer.mul f mi]
  linarith only [mul_le_mul_of_nonneg_left t.left (f.ps mi).le,Pointer.mul f mi]

theorem scale (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j)
    (x : Stations.Caps S b) (y : normed f j ≤ 3*delta f false i j)
    (h : normed f i ≤ normed f j) (g : 2*ang f c i ≤ ang f c j) :
    ScalarRange f j (ang f c j) := by
  have t := Tripod.triangle' f false c j i
  rw [Dial.flip] at t
  change ang f c j ≤ delta f false i j + ang f c i at t
  have q : delta f false i j ≤ ang f c i + ang f c j := Tripod.triangle ..
  constructor
  · linarith only [g,q,y,np f mj]
  linarith only [g,t,h,Gauge.normal_rate mi mj a x false]

end
end Voronoi.Pitch
