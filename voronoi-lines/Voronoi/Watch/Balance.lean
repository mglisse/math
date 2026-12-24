import Voronoi.Watch.Sphere

/-!
# Power of a line from a point of tangency
-/

namespace Voronoi.Watch

open Exponent Exponent.Count Nearest ContactOrder
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T U P : R3}
variable {r s b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}

namespace Sphere
variable (A : Sphere u)

theorem power (v : Site R3) :
    ‖v.residual A.center‖^2 = A.r^2 + ‖perp v A.q‖^2 -
      2*A.r*inner ℝ A.n (perp v A.q) - (A.r*read A.n v)^2 := by
  have g : v.residual A.center = A.r • A.n - (v.foot A.center - A.q) := by
    change A.q + A.r • A.n - v.foot A.center = _
    abel
  rw [g,norm_sub_sq_real,real_inner_smul_left,norm_smul,A.unit,mul_one,Real.norm_eq_abs,
    sq_abs,A.chord,norm_add_sq_real,real_inner_smul_right (perp v A.q),real_inner_comm v.u (perp v A.q),
    perp_orth,norm_smul,v.unit,mul_one,Real.norm_eq_abs,sq_abs,inner_add_right,
    real_inner_smul_right,read]
  ring

theorem clear (h : A.Safe v) :
    (A.r*read A.n v)^2 + 2*A.r*inner ℝ A.n (perp v A.q) ≤ ‖perp v A.q‖^2 := by
  have e := pow_le_pow_left₀ A.pos.le h 2
  rw [A.power] at e
  linarith only [e]

theorem balance (h : A.Tied v) :
    (A.r*read A.n v)^2 + 2*A.r*inner ℝ A.n (perp v A.q) = ‖perp v A.q‖^2 := by
  have e := congrArg (· ^ (2:ℕ)) (show A.r = ‖v.residual A.center‖ from h)
  dsimp only at e
  rw [A.power] at e
  linarith only [e]

theorem support (h : A.Tied v) :
    2*A.r*|inner ℝ A.n (perp v A.q)| ≤ (A.len v)^2 := by
  rw [← abs_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) A.pos),← abs_mul]
  have e := A.balance h
  have s := A.len_sq v
  exact abs_le.mpr (by constructor <;> linarith only [s,e,sq_nonneg ‖perp v A.q‖, sq_nonneg (A.r*read A.n v)])

theorem read_le (v : Site R3) : A.r*|read A.n v| ≤ A.len v := by
  rw [← abs_of_pos A.pos,← abs_mul]
  refine le_of_sq_le_sq ?_ (show 0 ≤ A.len v from norm_nonneg _)
  rw [sq_abs,A.len_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem perp_le (v : Site R3) : ‖perp v A.q‖ ≤ A.len v := by
  refine le_of_sq_le_sq ?_ (show 0 ≤ A.len v from norm_nonneg _)
  rw [A.len_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Sphere

end
end Voronoi.Watch
