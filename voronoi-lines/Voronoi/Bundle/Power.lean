import Voronoi.Bundle.Visit

/-!
# Two score comparisons with the transverse error retained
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

theorem opposite (p : Pose S i) (t : Pose S j)
    (hx : x ∈ i) (hy : y ∈ j) (ox : ‖(S.L x).p‖ ≤ S.d j) (oy : ‖(S.L y).p‖ ≤ S.d i) :
    ‖S.X j‖*(aim S j x)^2 + 2*inner ℝ ((S.L y).p-(S.L x).p) (view S i-view S j) ≤
      50000*(mass S i+mass S j) := by
  have a := p.power hx oy
  have b := t.power hy ox
  rw [← neg_sub,inner_neg_left] at b
  rw [inner_sub_right]
  linarith only [a,b,mul_nonneg p.length.le (sq_nonneg (aim S i y))]

theorem cost (p : Pose S i) (t : Pose S j)
    (hx : x ∈ i) (hy : y ∈ j) (ox : ‖(S.L x).p‖ ≤ S.d j) (oy : ‖(S.L y).p‖ ≤ S.d i)
    (bx : ‖(S.L x).p‖ ≤ E) (by₀ : ‖(S.L y).p‖ ≤ E) :
    ‖S.X j‖*(aim S j x)^2 ≤
      50000*(mass S i+mass S j) + 4*E*‖view S i-view S j‖ := by
  have a := opposite p t hx hy ox oy
  rw [← neg_sub (S.L x).p,inner_neg_left,inner_sub_right] at a
  linarith only [a,drift _ _ (view S i) (view S j) bx by₀]

/-- At the small contact the station square contributes only a small
fraction of the mark's mass. -/
theorem precise (p : Visit S c i x y) (oz : ‖(S.L v).p‖ ≤ c/10*S.d i) :
    2*inner ℝ ((S.L v).p-(S.L x).p) (view S i) + ‖S.X i‖ * (aim S i v)^2 ≤
      c^2/50 * mass S i := by
  have z : (S.L v).score (S.X i) ≤ (S.L x).score (S.X i) :=
    (S.s.mark i p.mem).wins.win p.hit.left v
  unfold Site.score at z
  have b := pow_le_pow_left₀ (abs_nonneg _) (((S.L x).sizes _).2.trans p.tiny) 2
  rw [sq_abs] at b
  apply le_of_mul_le_mul_left _ p.length
  rw [mul_add,mul_left_comm,p.dot,inner_sub_left,← mul_assoc ‖S.X i‖ ‖S.X i‖,← sq,
    ← mul_pow,p.station,sq_abs,mul_left_comm, p.moment]
  linarith only [z,b,pow_le_pow_left₀ (norm_nonneg _) oz 2,sq_nonneg ‖(S.L x).p‖]

theorem two_edges (p : Visit S c i x y) (t : Visit S c j u v)
    (ox : ‖(S.L x).p‖ ≤ S.d j) (ov : ‖(S.L v).p‖ ≤ c/10*S.d i)
    (bx : ‖(S.L x).p‖ ≤ E) (bv : ‖(S.L v).p‖ ≤ E) :
    ‖S.X i‖*(aim S i v)^2 ≤ c^2/50 * mass S i +
            50000*mass S j + 4*E*‖view S i-view S j‖ := by
  have l := precise p ov
  have r := t.power t.hit.right ox
  rw [← neg_sub,inner_neg_left] at l
  linarith only [l,r,drift _ _ (view S i) (view S j) bx bv,
    mul_nonneg t.length.le (sq_nonneg (aim S j x))]

theorem transverse_drift (p : Pose S i) (t : Pose S j)
    (hx : x ∈ i) (hy : y ∈ j) (ox : ‖(S.L x).p‖ ≤ S.d j) (oy : ‖(S.L y).p‖ ≤ S.d i)
    (close : ‖(S.L y).p - (S.L v).p‖ ≤ E) :
    2*inner ℝ ((S.L v).p-(S.L x).p) (view S i-view S j) ≤
      50000*(mass S i+mass S j) + 2*E*‖view S i-view S j‖ := by
  have a := opposite p t hx hy ox oy
  have b := (real_inner_le_norm ((S.L v).p-(S.L y).p) (view S i-view S j)).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_rev _ _).le.trans close) (norm_nonneg _))
  rw [inner_sub_left] at b a ⊢
  linarith only [a,b,mul_nonneg t.length.le (sq_nonneg (aim S j x))]

end
end Voronoi.Bundle
