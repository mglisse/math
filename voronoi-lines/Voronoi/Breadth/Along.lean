import Voronoi.Breadth.Support

/-!
# Motion between nearby contacts has little component along the lines
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}

private theorem cost_bound {z : ℝ} (p : 0 < r) (q : 0 < R)
    (u : 0 ≤ a) (v : 0 ≤ h) (pc : 0 < c) (sc : c ≤ 1)
    (b : h ≤ r*a) (d : 100*h ≤ c*c*R*a)
    (f : z^2 ≤ h^2+R*(h^2/r+2*a*h)) :
    |z|+h ≤ R*(c*a) := by
  have sm : 100*h ≤ c*R*a := by
    linarith only [d,mul_le_mul_of_nonneg_right sc (by positivity : 0 ≤ c*R*a)]
  have t : h ≤ R*a := by
    linarith only [sm,mul_le_mul_of_nonneg_right sc (mul_nonneg q.le u),v]
  have z₁ : h^2/r ≤ a*h := by
    rw [div_le_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_right b v]
  have z₂ : z^2 ≤ 4*h*R*a := by
    linarith only [f,mul_le_mul_of_nonneg_left z₁ q.le,mul_le_mul_of_nonneg_right t v]
  have z₃ : |z| ≤ R*(c*a)/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [z₂,mul_le_mul_of_nonneg_right d (mul_nonneg q.le u),mul_nonneg v (mul_nonneg q.le u)]
  linarith only [z₃,sm,v]

theorem along (mi : i ∈ S.M) (mx : x ∈ i) (mj : j ∈ S.M) (my : y ∈ j)
    (pc : 0 < c) (sc : c ≤ 1)
    (b : ‖S.Q j y-S.Q i x‖ ≤ S.r i*‖normal S i x-normal S j y‖)
    (l : 100*‖S.Q j y-S.Q i x‖ ≤ c*c*S.r j*‖normal S i x-normal S j y‖) :
    |inner ℝ (S.L x).u (normal S i x-normal S j y)| ≤ c*‖normal S i x-normal S j y‖ := by
  have r := S.positive_r _ mj
  have f := cost_bound (S.positive_r _ mi) r (norm_nonneg _) (norm_nonneg _)
    pc sc b l (line_cost mi mx mj my)
  have z := abs_real_inner_le_norm (S.L x).u (S.Q j y-S.Q i x)
  rw [(S.L x).unit,one_mul] at z
  have e : S.r j*inner ℝ (S.L x).u (normal S j y) =
      inner ℝ (S.L x).u (S.X j-S.Q i x)-inner ℝ (S.L x).u (S.Q j y-S.Q i x) := by
    rw [← real_inner_smul_right,residual mj,← inner_sub_right,sub_sub_sub_cancel_right]
  apply le_of_mul_le_mul_left _ r
  rw [inner_sub_right,normal_orth,zero_sub,abs_neg,← abs_of_pos r,← abs_mul,
    abs_of_pos r,e]
  exact (abs_sub _ _).trans ((add_le_add le_rfl z).trans f)

end
end Voronoi.Breadth
