import Voronoi.Bundle.Visit

/-!
# Two coordinates of a change of viewing direction
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}

theorem bearing {W : R3} (p : 0 < t) (u : ‖U‖ = 1) (b : t ≤ ‖W‖)
    (turn : 2*|inner ℝ U W| ≤ ‖W‖) (nx : ‖X‖ = 1) (ny : ‖Y‖ = 1)
    (cap : ‖X-Y‖ ≤ 1) :
    t*‖X-Y‖ ≤ 8*(t*(|inner ℝ U X|+|inner ℝ U Y|) +
                         |inner ℝ W X|+|inner ℝ W Y|) := by
  have v := p.trans_le b
  have eq (Z : R3) : ‖W‖ * |inner ℝ Z (Frame.direction W)| = |inner ℝ Z W| := by
    rw [← abs_of_pos v,← abs_mul,← real_inner_smul_right,← Frame.dir_eq v]
  have sep : |inner ℝ U (Frame.direction W)| ≤ 1-1/2 := by
    apply le_of_mul_le_mul_left _ v
    rw [eq]
    linarith only [turn]
  have z := across (by norm_num : (0:ℝ) < 1/2) u (Frame.dir_unit v) sep X Y nx ny cap
  rw [real_inner_comm X (Frame.direction W),real_inner_comm Y (Frame.direction W)] at z
  have l (Z : R3) : t*|inner ℝ Z (Frame.direction W)| ≤ |inner ℝ W Z| :=
    (mul_le_mul_of_nonneg_right b (abs_nonneg _)).trans_eq ((eq Z).trans
      (congrArg (fun r : ℝ => |r|) (real_inner_comm _ _)))
  linarith only [mul_le_mul_of_nonneg_left z p.le, l X, l Y]

/-- Using the normalized difference of directions loses just one
power of the angle, even if the two lines are nearly parallel. -/
theorem axes (a : ‖U‖ = 1) (b : ‖V‖ = 1) (p : 0 < τ) (q : 0 < θ)
    (lo : τ*θ ≤ ‖U-V‖) (hi : ‖U-V‖ ≤ 1)
    (nx : ‖X‖ = 1) (ny : ‖Y‖ = 1) (cap : ‖X-Y‖ ≤ 1) :
    θ*‖X-Y‖ ≤ (16/τ) * (|inner ℝ U X|+|inner ℝ V X|+
                  |inner ℝ U Y|+|inner ℝ V Y|) := by
  have eq : ‖U-V‖^2 = 2*inner ℝ U (U-V) := by
    rw [norm_sub_sq_real,inner_sub_right,real_inner_self_eq_norm_sq,a,b]
    ring
  have v := sq_nonneg ‖U-V‖
  have tr : 2*|inner ℝ U (U-V)| ≤ ‖U-V‖ := by
    rw [abs_of_nonneg (by linarith only [eq,v] : 0 ≤ inner ℝ U (U-V)),← eq,sq]
    exact mul_le_of_le_one_right (norm_nonneg _) hi
  have z := bearing (mul_pos p q) a lo tr nx ny cap
  rw [inner_sub_left,inner_sub_left] at z
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  have k := lo.trans hi
  linarith only [z,abs_sub (inner ℝ U X) (inner ℝ V X),abs_sub (inner ℝ U Y) (inner ℝ V Y),
    mul_le_mul_of_nonneg_right k (add_nonneg (abs_nonneg (inner ℝ U X))
      (abs_nonneg (inner ℝ U Y))),abs_nonneg (inner ℝ V X),abs_nonneg (inner ℝ V Y)]

end
end Voronoi.Bundle
