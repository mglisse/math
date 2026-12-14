import Voronoi.Transverse.Link

/-!
# One reference axis and the tilt of each earlier direction
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b q a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

def coef (K B : ℝ) := 1+100000*B+8*K+1608*K*B
def span (K B : ℝ) := K*(2*coef K B+402*B)
def speed (K B : ℝ) := 100000*B+4*span K B

theorem solve (pk : 0 < K) (pb : 0 < B) (pa : 0 < p) (h : R^2 ≤
    100000*B*p^2 + 4*p*(K*(2*R+402*B*p))) : R ≤ coef K B*p := by
  rcases le_total R p with t|t
  · exact t.trans (le_mul_of_one_le_left pa.le (by
      unfold coef
      linarith only [pb,pk,mul_pos pk pb]))
  apply le_of_mul_le_mul_left _ (pa.trans_le t)
  unfold coef
  have v := mul_le_mul_of_nonneg_right t pa.le
  linarith only [h,mul_le_mul_of_nonneg_left v pb.le,
    mul_le_mul_of_nonneg_left v (mul_pos pk pb).le,mul_pos (pa.trans_le t) pa]

namespace Link
variable {w z : S.label} (h : Link S i j x y w z K η ε B)
include h

theorem view_gap : ‖view S i-view S j‖ ≤ span K B*aperture S i := by
  let R := max (aim S i w) (aim S i z)
  have ub := h.via R (le_max_left _ _) (le_max_right _ _)
  have t : R^2 ≤ 100000*B*aperture S i^2 +
      4*aperture S i*‖view S i-view S j‖ := by
    rcases max_choice (aim S i w) (aim S i z) with f|f
    · exact (congrArg (fun t => t^2) f).le.trans (h.tilt (.inl rfl))
    · exact (congrArg (fun t => t^2) f).le.trans (h.tilt (.inr rfl))
  have p := mul_pos (by norm_num : (0:ℝ) < 4) h.first.pose.ap
  have g : R ≤ coef K B*aperture S i := solve h.plan.pk h.bp h.first.pose.ap
    (t.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ub p.le)))
  unfold span
  linarith only [ub,mul_le_mul_of_nonneg_left g h.plan.pk.le]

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
