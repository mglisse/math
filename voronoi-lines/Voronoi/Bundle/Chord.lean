import Voronoi.Bundle.Frames
import Voronoi.Bundle.Power

/-!
# Measuring the turn with a difference of offsets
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

/-- A witness on a fixed transverse scale. The positive number h
bounds both offsets, and their difference is at least c h. -/
structure Chord (S : Sample R3 χ) (c θ h : ℝ) (i : Finset S.label) (x y : S.label) : Prop
    extends Visit S c i x y where
  ph : 0 < h
  left : ‖(S.L x).p‖ ≤ h
  right : ‖(S.L y).p‖ ≤ h
  apart : c*h ≤ ‖(S.L x).p-(S.L y).p‖
  wide : h ≤ S.d i
  slope : ‖(S.L y).u-(S.L x).u‖ ≤ θ
  step : 2*θ ≤ c

def close (S : Sample R3 χ) (c h : ℝ) (x u : S.label) :=
  ‖(S.L u).p-(S.L x).p‖ ≤ c*h/64

namespace Chord

variable (p : Chord S c θ h i x y)
include p

theorem transverse :
    2*|inner ℝ (S.L x).u ((S.L x).p-(S.L y).p)| ≤ ‖(S.L x).p-(S.L y).p‖ := by
  have s := abs_real_inner_le_norm ((S.L y).u-(S.L x).u) (S.L y).p
  have r := mul_le_mul p.slope p.right (norm_nonneg _) ((norm_nonneg _).trans p.slope)
  rw [inner_sub_left,Site.direction_orth] at s
  rw [inner_sub_right,Site.direction_orth]
  linarith only [s,r,p.apart,mul_le_mul_of_nonneg_right p.step p.ph.le]

theorem turn (t : Chord S c θ h j u v) (a : close S c h x u) (b : close S c h y v) :
    2*|inner ℝ ((S.L x).p-(S.L y).p) (view S i-view S j)| ≤
      50000*(mass S i+mass S j) + c*h/32*‖view S i-view S j‖ := by
  have low := transverse_drift p.toPose t.toPose p.hit.left t.hit.right
    (p.left.trans t.wide) (t.right.trans p.wide) b
  have high := transverse_drift p.toPose t.toPose p.hit.right t.hit.left
    (p.right.trans t.wide) (t.left.trans p.wide) a
  rw [← neg_sub,inner_neg_left] at low
  rcases le_total 0 (inner ℝ ((S.L x).p-(S.L y).p) (view S i-view S j)) with e|e
  · rw [abs_of_nonneg e]; linarith only [high]
  rw [abs_of_nonpos e]; linarith only [low]

theorem offset : |inner ℝ ((S.L x).p-(S.L y).p) (view S i)| ≤ 25000*mass S i := by
  have a := p.offset_pos
  rw [abs_of_nonneg (by linarith only [a,mul_nonneg (sq_nonneg c) p.ma.le] :
      0 ≤ inner ℝ ((S.L x).p-(S.L y).p) (view S i))]
  linarith only [p.offset_le]

theorem at_other (t : Chord S c θ h j u v) (a : close S c h x u) (b : close S c h y v) :
    |inner ℝ ((S.L x).p-(S.L y).p) (view S j)| ≤
      50000*(mass S i+mass S j)+c*h/64*‖view S i-view S j‖ := by
  have z := p.turn t a b
  rw [inner_sub_right,abs_sub_comm] at z
  linarith only [p.offset,z,t.ma,abs_sub_abs_le_abs_sub
    (inner ℝ ((S.L x).p-(S.L y).p) (view S j))
    (inner ℝ ((S.L x).p-(S.L y).p) (view S i))]

end Chord

end
end Voronoi.Bundle
