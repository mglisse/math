import Voronoi.Axial.Determinant

/-!
# Aligned chords even when feet are far from the origin
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l : Site E}
variable {u v w p q z X Y Z U V : E}
variable {a b c d e g h m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

theorem acute_of_relative (h : 2*‖u-v‖ < ‖u‖ + ‖v‖) : 0 < inner ℝ u v := by
  have p := mul_self_lt_mul_self (show 0 ≤ 2*‖u-v‖ by positivity) h
  nlinarith only [p,norm_sub_sq_real u v,sq_nonneg (‖u‖-‖v‖),sq_nonneg ‖u‖,sq_nonneg ‖v‖]

namespace Control
variable (reg : Control f t i j k l)
  (P : Pair f t ρ s η ε i j) (Q : Pair f t ρ s η ε k l)
  (z₁ : i.score (point f t ρ s) = j.score (point f t ρ s))
  (z₂ : k.score (point f t ρ s) = l.score (point f t ρ s))
include reg P Q z₁ z₂

theorem parallel_model :
    ‖view f t (k.u-l.u) • model f t ρ s i j - view f t (i.u-j.u) • model f t ρ s k l‖ ≤
      176 * ε * (size f t ρ s i j * view f t (k.u-l.u) + size f t ρ s k l * view f t (i.u-j.u)) := by
  rw [show view f t (k.u-l.u) • model f t ρ s i j - view f t (i.u-j.u) • model f t ρ s k l =
      (inner ℝ (gap i j s) f.T * view f t (k.u-l.u) -
        inner ℝ (gap k l s) f.T * view f t (i.u-j.u)) • cross f t by unfold model; module,
    norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (cross_le f P.pt P.ht) (abs_nonneg _)).trans
    (by linarith only [reg.at_tie P Q z₁ z₂])

theorem parallel :
    ‖view f t (k.u-l.u) • chord f t ρ s i j - view f t (i.u-j.u) • chord f t ρ s k l‖ ≤
      210 * ε * (size f t ρ s i j * view f t (k.u-l.u) + size f t ρ s k l * view f t (i.u-j.u)) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (view f t (k.u-l.u) • model f t ρ s i j) _).trans ?_
  refine (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _
    (view f t (i.u-j.u) • model f t ρ s k l) _)).trans ?_
  rw [← smul_sub,norm_sub_rev (view f t (i.u-j.u) • model f t ρ s k l),← smul_sub,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Q.positive,abs_of_pos P.positive]
  linarith only [reg.parallel_model P Q z₁ z₂,
    mul_le_mul_of_nonneg_left (P.approx z₁) Q.positive.le,
    mul_le_mul_of_nonneg_left (Q.approx z₂) P.positive.le]

/-- At simultaneous ties z₁ common positive ordering of the two slopes
determines z₁ common orientation of the two contact chords. -/
theorem acute : 0 < inner ℝ (chord f t ρ s i j) (chord f t ρ s k l) := by
  have v := mul_pos P.pos Q.positive
  have w := mul_pos Q.pos P.positive
  have c := mul_le_mul_of_nonneg_right P.tiny (add_pos v w).le
  have d : 2*‖view f t (k.u-l.u) • chord f t ρ s i j - view f t (i.u-j.u) • chord f t ρ s k l‖ <
      ‖view f t (k.u-l.u) • chord f t ρ s i j‖ + ‖view f t (i.u-j.u) • chord f t ρ s k l‖ := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Q.positive,abs_of_pos P.positive]
    linarith only [v,w,c,reg.parallel P Q z₁ z₂,
      mul_le_mul_of_nonneg_right P.lower Q.positive.le,mul_le_mul_of_nonneg_right Q.lower P.positive.le]
  have r := acute_of_relative d
  rw [real_inner_smul_left,real_inner_smul_right] at r
  exact pos_of_mul_pos_right (pos_of_mul_pos_right r Q.positive.le) P.positive.le

end Control

end
end Voronoi.Axial
