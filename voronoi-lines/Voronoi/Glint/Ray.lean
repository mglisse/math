import Voronoi.Glint.Chords

/-!
# One transverse observation on each long pair
-/

namespace Voronoi.Glint

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer Beacon

theorem ray (a : S.Hit i x y) (l : f.height i ≤ 18*Powers.width S i x y) :
    Ray (Voronoi.Watch.atMark a.mem a.left) (S.L y) (S.d i) (f.height i) := by
  have g : Steering.gap (S.L x) (S.L y) ≤ 8*f.a i :=
    f.group.near _ a.mem _ a.left _ a.right
  refine ⟨(tips a).tie,S.positive_d _ a.mem,f.ph a.mem,small f a.mem,
    upper a,bound f a,?_,?_,?_⟩
  · have h : 0 ≤ Steering.gap (S.L x) (S.L y) := norm_nonneg _
    linarith only [l,(tips a).almost,mul_le_mul_of_nonneg_right (upper a) h,f.ph a.mem]
  · unfold Model.height
    linarith only [mul_le_mul_of_nonneg_left g (S.positive_d _ a.mem).le,
      mul_pos (f.pa a.mem) (S.positive_d _ a.mem)]
  have r : 10^4 * f.a i ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10)
      (by decide : 4 ≤ 300)) (f.pa a.mem).le).trans (f.small a.mem)
  linarith only [g,r,f.pa a.mem]

theorem thick (f : Model S p) (m : i ∈ S.M) (e : Bool) :
    f.height i ≤ 18*Powers.width S i (f.R.atEnd e i) (f.R.z i) := (Climb.long f m e).thick

theorem measure (f : Model S p) (m : i ∈ S.M) :
    S.r i * theta f i * f.height i = S.d i ^ 2 := by
  rw [theta,mul_div_cancel₀ _ (S.positive_r _ m).ne',Dial.identity f m]

end
end Voronoi.Glint
