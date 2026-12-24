import Voronoi.Widths.Projection

/-!
# Bounding the turn in terms of just one of the two offsets
-/

namespace Voronoi.Widths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder ShortPairs Soft
variable {o : Bool} {a₁ b₁ h : ℝ}

theorem perpendicular (j : Finset S.label) (cap : Chords.slope S x y ≤ 1/2) :
    2*|inner ℝ (S.L x).u (offset S j x y)| ≤ ‖offset S j x y‖ := by
  have g : inner ℝ (S.L y).u (offset S j x y) = 0 := by
    rw [show offset S j x y = -(S.L y).residual (S.Q j x) by
      simp [offset,Site.residual],inner_neg_right,Site.residual_orth,neg_zero]
  have h := abs_real_inner_le_norm ((S.L y).u-(S.L x).u) (offset S j x y)
  rw [inner_sub_left,g,zero_sub,abs_neg] at h
  unfold Chords.slope at cap
  linarith only [h,mul_le_mul_of_nonneg_right cap (norm_nonneg (offset S j x y))]

/-- Divide only by the transverse distance at the later, larger sphere.
A large change in this distance is allowed. -/
theorem turn (b : S.Hit i x y) (f : S.Hit j x y)
    (cap : Chords.slope S x y ≤ 1/2) (small : angle S i j x ≤ 1)
    (p : 0 < size S j x y) (l : S.r i ≤ S.r j) :
    size S j x y * (S.r i * angle S i j x) ≤
      8*((length S i x y + ‖S.Q i x-S.Q j x‖)*length S i x y + length S j x y ^ 2) := by
  have g := Bundle.bearing p (S.L x).unit (norm_offset S j x y).symm.le
    (perpendicular j cap) (norm_normal b.mem b.left) (norm_normal f.mem f.left) small
  rw [normal_orth,normal_orth,abs_zero,add_zero,mul_zero,zero_add,← ShortPairs.angle,
    real_inner_comm _ (offset S j x y),real_inner_comm _ (offset S j x y)] at g
  have w := (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (own f)
  linarith only [mul_le_mul_of_nonneg_left g (S.positive_r _ b.mem).le,shifted b j,w]

end
end Voronoi.Widths
