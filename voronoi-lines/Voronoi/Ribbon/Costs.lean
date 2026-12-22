import Voronoi.Pin.Support
import Voronoi.Bundle.BandTest

/-!
# A comparison charging only the selected contacts
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

/-- The selected contact and the transverse scale both fit within the
same allowance after squaring and dividing by the viewing distance. -/
structure Bill (S : Sample R3 χ) (h B : ℝ) (i : Finset S.label) (x : S.label) : Prop
    extends Pose S i where
  memx : x ∈ i
  off : ‖(S.L x).p‖ ≤ h
  fee : h^2 ≤ ‖S.X i‖*B
  foot : ‖S.Q i x‖^2 ≤ ‖S.X i‖*B

namespace Bill
variable (p : Bill S h B i x)
include p

theorem side (o : ‖(S.L y).p‖ ≤ h) :
    2*inner ℝ ((S.L y).p-(S.L x).p) (view S i) + ‖S.X i‖*(aim S i y)^2 ≤ 2*B := by
  have t := (S.s.mark i p.mem).wins.win p.memx y
  unfold Site.score at t
  have a := (pow_le_pow_left₀ (abs_nonneg _) ((S.L x).sizes (S.X i)).2 2).trans p.foot
  rw [sq_abs] at a
  apply le_of_mul_le_mul_left _ p.length
  rw [mul_add,mul_left_comm,p.dot,inner_sub_left,← mul_assoc ‖S.X i‖ ‖S.X i‖,← sq,
    ← mul_pow,p.station,sq_abs]
  linarith only [t,a,(pow_le_pow_left₀ (norm_nonneg _) o 2).trans p.fee,sq_nonneg ‖(S.L x).p‖]

theorem drift_bound (t : Bill S h C j u) :
    ‖S.X j‖*(aim S j x)^2 ≤ 2*(B+C) + 4*h*‖view S i-view S j‖ := by
  have a := p.side t.off
  rw [← neg_sub,inner_neg_left] at a
  linarith only [a,t.side p.off,drift _ _ (view S i) (view S j) p.off t.off,
    mul_nonneg p.length.le (sq_nonneg (aim S i u))]

theorem aim_bound : h*aim S i x ≤ B := by
  have a := (pow_le_pow_left₀ (abs_nonneg _) ((S.L x).sizes (S.X i)).2 2).trans p.foot
  apply le_of_mul_le_mul_left _ p.length
  rw [mul_left_comm,p.station]
  linarith only [p.fee,a,sq_nonneg (h-|(S.L x).station (S.X i)|)]

theorem pos : 0 ≤ B := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans p.fee) p.length

theorem product (z : ℝ) : 256*h*z ≤ ‖S.X i‖*z^2 + 16384*B := by
  apply le_of_mul_le_mul_left _ p.length
  linarith only [sq_nonneg (‖S.X i‖ * z - 128*h),p.fee]

theorem offset (t : Bill S h B i y) :
    |inner ℝ ((S.L x).p-(S.L y).p) (view S i)| ≤ B := by
  have a := p.side t.off
  rw [← neg_sub,inner_neg_left] at a
  exact abs_le.mpr ⟨by linarith only [a,mul_nonneg p.length.le (sq_nonneg (aim S i y))],
    by linarith only [t.side p.off,mul_nonneg p.length.le (sq_nonneg (aim S i x))]⟩

theorem relative (t : Bill S h C j u) (near : close S c h y u) :
    2*inner ℝ ((S.L y).p-(S.L x).p) (view S i-view S j) ≤
      2*(B+C)+c*h/32*‖view S i-view S j‖ := by
  have a := t.side p.off
  rw [← neg_sub,inner_neg_left] at a
  have b := (real_inner_le_norm ((S.L y).p-(S.L u).p) (view S i-view S j)).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_rev _ _).le.trans near) (norm_nonneg _))
  have g := p.side t.off
  rw [inner_sub_left] at b a g ⊢
  rw [inner_sub_right,inner_sub_right]
  rw [inner_sub_right,inner_sub_right] at b
  linarith only [a,b,g,mul_nonneg p.length.le (sq_nonneg (aim S i u)),
    mul_nonneg t.length.le (sq_nonneg (aim S j x))]

end Bill

theorem advance (p : Bill S h B i x) (t : Pose S j)
    (n : u ∈ j) (o : ‖(S.L u).p‖ ≤ h) (ord : ‖S.X i‖ ≤ ‖S.X j‖)
    (small : ‖S.Q j u‖^2 ≤ ‖S.X i‖*B) : Bill S h B j u := by
  have a := mul_le_mul_of_nonneg_right ord p.pos
  exact ⟨t,n,o,p.fee.trans a,small.trans a⟩

end
end Voronoi.Ribbon

