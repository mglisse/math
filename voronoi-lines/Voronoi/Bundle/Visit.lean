import Voronoi.Transverse.Plan
import Voronoi.Guard.All

/-!
# Two quantities attached to a mixed pair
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

/-- The feet at a witness have been placed on the two sides of the
size test. The gap lets us compare both the projections of the line
directions and the projections of the fixed offsets. -/
structure Visit (S : Sample R3 χ) (c : ℝ) (i : Finset S.label) (x y : S.label) : Prop
    extends Pose S i where
  hit : S.Hit i x y
  pc : 0 < c
  cap : c ≤ 1
  tiny : ‖S.Q i x‖ ≤ c/10*S.d i
  big : 4*c*S.d i ≤ ‖S.Q i y‖
  off : ‖(S.L y).p‖ ≤ c/10*S.d i

namespace Visit
variable (p : Visit S c i x y)
include p

theorem small : aim S i x ≤ c/10*aperture S i := by
  apply le_of_mul_le_mul_left _ p.length
  rw [p.station,mul_left_comm,p.spread]
  exact ((S.L x).sizes _).2.trans p.tiny

theorem large : 3*c*aperture S i ≤ aim S i y := by
  have t := norm_add_le (S.L y).p ((S.L y).station (S.X i) • (S.L y).u)
  rw [norm_smul,Real.norm_eq_abs,(S.L y).unit,mul_one] at t
  change ‖S.Q i y‖ ≤ _ at t
  apply le_of_mul_le_mul_left _ p.length
  rw [p.station,mul_left_comm,p.spread]
  linarith only [t,p.big,p.off,mul_pos p.pc p.pd]

theorem diff :
    2*c*aperture S i ≤ |inner ℝ ((S.L y).u-(S.L x).u) (view S i)| := by
  have z := p.small
  have v := p.large
  unfold aim at z v
  rw [inner_sub_left]
  linarith only [v,z,mul_pos p.pc p.ap,abs_sub_abs_le_abs_sub
    (inner ℝ (S.L y).u (view S i)) (inner ℝ (S.L x).u (view S i))]

theorem offset_pos :
    8*c^2 * mass S i ≤ 2*inner ℝ ((S.L x).p-(S.L y).p) (view S i) := by
  have z := p.toPose.gap p.hit (η:=4*c) (by linarith only [p.tiny,mul_pos p.pc p.pd])
    p.big (by linarith only [p.off,mul_pos p.pc p.pd])
  linarith only [z]

theorem offset_le :
    2*inner ℝ ((S.L x).p-(S.L y).p) (view S i) ≤ 50000 * mass S i := by
  have z := p.toPose.power (y:=x) p.hit.right
    (by linarith only [((S.L x).sizes (S.X i)).1.trans p.tiny,p.pd,
      mul_le_mul_of_nonneg_right p.cap p.pd.le])
  exact le_trans (le_add_of_nonneg_right (mul_nonneg p.length.le (sq_nonneg _))) z

theorem diff_upper (h : Visit S c j x y) :
    2*c*aperture S i ≤ 402*aperture S j + ‖(S.L y).u-(S.L x).u‖*‖view S i-view S j‖ := by
  let z := (S.L y).u-(S.L x).u
  have g : |inner ℝ z (view S j)| ≤ 402*aperture S j := by
    unfold z
    rw [inner_sub_left]
    exact (abs_sub _ _).trans (by
      have u := h.projection h.hit.right
      have v := h.projection h.hit.left
      unfold aim at u v
      linarith only [u,v])
  have t := abs_real_inner_le_norm z (view S i-view S j)
  rw [inner_sub_right] at t
  refine p.diff.trans ?_
  change |inner ℝ z (view S i)| ≤ 402*aperture S j + ‖z‖*_
  linarith only [g,(abs_sub_abs_le_abs_sub _ _).trans t]

end Visit

end
end Voronoi.Bundle
