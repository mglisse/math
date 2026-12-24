import Voronoi.Pointer.Scales

/-!
# Station scales in the scalar order are small compared with the diameter
-/

namespace Voronoi.Pointer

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

theorem compressed (f : Model S p) (mi : i ∈ S.M) :
    10^120*f.len i ≤ S.d i :=
  (mul_le_mul_of_nonneg_left (f.origin mi) (by norm_num)).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10)
      (by decide : 120 ≤ 300)) (f.ph mi).le).trans (f.fine mi))

theorem scalar_width (mi : i ∈ S.M) (thin : Thin f margin i) (h : f.H i ≤ Batch.cutoff*f.t i) :
    10^120*f.width i ≤ f.sigma i*S.d i := by
  rcases thin with y|y
  · have v := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h (f.ps mi).le) (f.pa mi).le
    rw [f.identity mi] at v
    have r := y.trans_le v
    rw [f.group.size _ mi]
    unfold margin Batch.cutoff at r
    linarith only [r]
  unfold margin at y
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10)
    (by decide : 120 ≤ 200)) (nw f mi)).trans y.le

theorem scalar_cost (mi : i ∈ S.M) (thin : Thin f margin i) (h : f.H i ≤ Batch.cutoff*f.t i) :
    10^100*basic f i ≤ S.d i := by
  have y : 10^120 * (f.width i/f.sigma i) ≤ S.d i := by
    rw [← mul_div_assoc,div_le_iff₀ (f.ps mi),mul_comm (S.d i)]
    exact scalar_width mi thin h
  unfold basic allowance
  linarith only [compressed f mi,y,S.positive_d _ mi]

end
end Voronoi.Pointer
