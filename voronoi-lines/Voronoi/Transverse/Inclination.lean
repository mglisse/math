import Voronoi.Transverse.Link

/-!
# One reference axis and the tilt of each earlier direction
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {s t r d n m k b q a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

def span (K B : ℝ) := K*(1+B)
def speed (K B : ℝ) := 100000*B+4*span K B

namespace Link
variable {w z : S.label} (h : Link S i j x y w z K η ε B)
include h

theorem view_gap : ‖view S i-view S j‖ ≤ span K B*aperture S i := by
  have b := h.first.transverse.compare h.last.transverse h.first.pose h.last.pose
    h.first.hit.left h.last.hit.left
    ((((S.L x).sizes _).1.trans (h.first.pose.size _ h.first.hit.left)).trans
      (mul_le_mul_of_nonneg_left h.order (by norm_num)))
    ((h.common _ (.inl rfl)).trans (le_mul_of_one_le_left h.first.pose.pd.le (by norm_num))) h.cap
  unfold span
  linarith only [b,mul_le_mul_of_nonneg_left h.short h.plan.pk.le]

theorem vector_gap : ‖S.X i-‖S.X i‖ • view S j‖ ≤ span K B*S.d i := by
  have t := mul_le_mul_of_nonneg_left h.view_gap h.first.pose.length.le
  rw [← Real.norm_of_nonneg h.first.pose.length.le,← norm_smul,smul_sub,
    ← h.first.pose.rep,Real.norm_of_nonneg h.first.pose.length.le,
    mul_left_comm (‖S.X i‖),h.first.pose.spread] at t
  exact t

theorem other_square :
    (S.d j * aim S j y)^2 ≤ B*speed K B*(mass S i)^2 := by
  have a : ‖S.X j‖ * aim S j y ^ 2 ≤ speed K B * mass S i := by
    unfold speed mass
    have m := h.joint (.inr rfl) (.inl rfl)
    rw [mass] at m
    linarith only [m,mul_nonneg h.first.pose.length.le (sq_nonneg (aim S i w)),
      mul_le_mul_of_nonneg_left h.view_gap h.first.pose.pd.le]
  rw [mul_pow,← h.last.pose.moment,mul_comm _ (mass S j),mul_assoc]
  exact (mul_le_mul h.bound a (by positivity) (mul_pos h.bp h.first.pose.ma).le).trans_eq
    (by ring)
end Link

end
end Voronoi.Transverse
