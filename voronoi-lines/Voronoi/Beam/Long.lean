import Voronoi.Dial.Bands
import Voronoi.Midpoints.Vector

/-!
# Long chords and the error allowed in comparing two normals
-/

namespace Voronoi.Beam

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
open Midpoints (motion)

abbrev Long (f : Model S p) (i : Finset S.label) (x y : S.label) :=
  Leaps.Long S f.a f.root 68719476736 i x y

/-- The factor on the left suffices independently of the two radii
and of the ratio of the two aspect ratios. -/
def Calm (f : Model S p) (i j : Finset S.label) (x : S.label) :=
  10^10*S.r i*S.r j*angle S i j x ≤ S.r j*f.t i + S.r i*f.t j

theorem Calm.symm (a : Calm f i j x) : Calm f j i x := by
  unfold Calm ShortPairs.angle at *
  rwa [norm_sub_rev,mul_right_comm (10^10 : ℝ),add_comm]

theorem thin (f : Model S p) (m : i ∈ S.M) : 10^12*f.height i ≤ S.d i :=
  (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 12 ≤ 300))
    (f.ph m).le).trans (f.fine m)

variable (f : Model S p) (b : Long f i x y)
include b

theorem upper : length S i x y ≤ S.d i := Aspect.span b.hit.mem b.hit.left b.hit.right

theorem off : Powers.width S i x y ≤ f.height i :=
  max_le ((f.group.band _ b.hit.mem).2 _ b.hit.left _ b.hit.right)
    ((f.group.band _ b.hit.mem).2 _ b.hit.right _ b.hit.left)

theorem slope : Bundle.gap (S.L x).u (S.L y).u ≤ 8*f.a i := by
  apply le_of_mul_le_mul_right _ (S.positive_d _ b.hit.mem)
  have z : Bundle.gap (S.L x).u (S.L y).u*length S i x y ≤ 4*f.height i :=
    (Powers.gap_length b.hit).trans (mul_le_mul_of_nonneg_left (off f b) (by norm_num))
  unfold Model.height at z
  linarith only [mul_le_mul_of_nonneg_left b.span (Bundle.gap_nonneg (S.L x).u (S.L y).u),z]

theorem turn : Bundle.gap (S.L x).u (S.L y).u*f.t i ≤ 8*S.d i := by
  have v := mul_le_mul_of_nonneg_right (slope f b) (f.pt b.hit.mem).le
  linarith only [v,f.group.size i b.hit.mem]

theorem projection :
    ‖Height.h (S.L y).u (S.Q i y-S.Q i x)‖ ≤ f.height i := by
  rw [←neg_sub (S.Q i x),map_neg,norm_neg]
  exact f.measured.across b.hit.mem b.hit.right b.hit.left

theorem axial :
    S.d i ≤ 3*|inner ℝ (S.L y).u (S.Q i y-S.Q i x)| := by
  have v := Midpoints.span (S.L y).unit (S.Q i y-S.Q i x)
  rw [←length] at v
  linarith only [v,projection f b,thin f b.hit.mem,b.span,S.positive_d _ b.hit.mem]

end
end Voronoi.Beam
