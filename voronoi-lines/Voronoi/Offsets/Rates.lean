import Voronoi.Offsets.Project

/-!
# A comparison of chord lengths divided by radii
-/

namespace Voronoi.Offsets

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value angle
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open ShortPairs Soft

theorem slow (f : S.Hit i x y) (g : S.Hit j x y)
    (axial : 10*size S i x y ≤ length S i x y)
    (small : Chords.slope S x y ≤ 1/2) (cap : angle S i j x ≤ 1)
    (thin : 10000*Chords.slope S x y * length S i x y ≤ size S i x y)
    (later : length S j x y ≤ B)
    (base : size S j x y = Chords.slope S x y * B)
    (far : 1000000*size S j x y ≤ size S i x y) :
    500000*B ≤ ‖S.Q j x-S.Q i x‖ ∧
    ‖S.Q j x-S.Q i x‖ * rate S i x y ≤ 100 * B * rate S j x y := by
  have b := (length_pos g).trans_le later
  have s := slant f axial
  have h := size_shift S j i x y
  have high : 500000*B ≤ ‖S.Q j x-S.Q i x‖ := by
    apply le_of_mul_le_mul_left _ s
    rw [base] at far h
    linarith only [h,far,mul_pos s b]
  have low : 1000*length S i x y ≤ ‖S.Q j x-S.Q i x‖ := by
    apply le_of_mul_le_mul_left _ s
    rw [base] at far h
    linarith only [h,far,thin,mul_pos s b]
  refine ⟨high,?_⟩
  have c := compare f g axial small
  rw [base] at c
  have d := mul_le_mul_of_nonneg_left (two f g small cap) b.le
  linarith only [c,d,mul_le_mul_of_nonneg_right high (rate_pos f).le,
    mul_le_mul_of_nonneg_right low (rate_pos f).le,
    mul_le_mul_of_nonneg_right later (rate_pos g).le,mul_pos b (rate_pos g)]

end
end Voronoi.Offsets
