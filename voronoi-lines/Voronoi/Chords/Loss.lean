import Voronoi.Chords.Speed

/-!
# A sharper score inequality at the shared large end
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

variable (p : Mixed S c i x y) (t₀ : Mixed S c j u y)
include p

theorem shift_diff :
    aim S j y - aim S j x ≤ 402*aperture S i + slope S x y * change S i j := by
  have v := travel_angle S j i y x
  change aim S j y ≤ aim S j x + aim S i y + aim S i x + slope S x y * change S j i at v
  rw [change_symm] at v
  linarith only [v,p.projection p.hit.right,p.projection p.hit.left]

include t₀
theorem loss :
    ‖S.X j‖*(aim S j y^2 - aim S j x^2) ≤
      402*S.d j*(402*aperture S i + slope S x y * change S i j) := by
  let r := 402*aperture S i + slope S x y * change S i j
  have n : 0 ≤ r := add_nonneg (mul_nonneg (by norm_num) p.ap.le)
    (mul_nonneg p.ps.le (norm_nonneg _))
  have small : aim S j y^2 - aim S j x^2 ≤ 402*aperture S j*r := by
    have d : 0 ≤ aim S j y := abs_nonneg _
    have a : aim S j y - aim S j x ≤ r := shift_diff p
    linarith only [sq_nonneg (aim S j y - aim S j x),mul_le_mul_of_nonneg_left a d,
      mul_le_mul_of_nonneg_right (t₀.projection t₀.hit.right) n]
  apply le_trans (mul_le_mul_of_nonneg_left small t₀.length.le)
  rw [← mul_assoc,mul_left_comm _ (402:ℝ),t₀.spread]

theorem movement (l : ‖(S.L x).p‖ ≤ S.d j) :
    2*inner ℝ (spanVec S x y) (view S j) ≤
      402*S.d j*(402*aperture S i+slope S x y*change S i j) +
      2*width S x y*aperture S j := by
  have a : ‖(S.L y).p‖ ≤ S.d j := t₀.off.trans (by
    linarith only [mul_le_mul_of_nonneg_right p.cap t₀.pd.le,t₀.pd])
  have b : ‖(S.L x).p‖^2 - ‖(S.L y).p‖^2 ≤ 2*width S x y*S.d j := by
    have d : ‖(S.L x).p‖-‖(S.L y).p‖ ≤ width S x y := norm_sub_norm_le _ _
    have r : ‖(S.L x).p‖+‖(S.L y).p‖ ≤ 2*S.d j := by linarith only [l,a]
    linarith only [mul_le_mul d r (add_nonneg (norm_nonneg _) (norm_nonneg _)) p.pw.le]
  have z : (S.L x).score (S.X j) ≤ (S.L y).score (S.X j) :=
    (S.s.mark _ t₀.mem).wins.win t₀.hit.right x
  unfold Site.score at z
  apply le_trans _ (add_le_add_left (loss p t₀) (2*width S x y*aperture S j))
  apply le_of_mul_le_mul_left _ t₀.length
  rw [mul_left_comm,t₀.dot,spanVec,inner_sub_left,mul_add,← mul_assoc ‖S.X j‖ ‖S.X j‖,← sq,
    mul_sub (‖S.X j‖^2),← mul_pow,← mul_pow,t₀.station,t₀.station,sq_abs,sq_abs,
    mul_left_comm ‖S.X j‖,t₀.spread]
  linarith only [z,b]

end
end Voronoi.Chords
