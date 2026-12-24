import Voronoi.Watch.Sphere

/-!
# Displacement of the perpendicular along the line
-/

namespace Voronoi.Watch

open Exponent Exponent.Count Nearest ContactOrder
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T U P : R3}
variable {r s b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}

def slope (u v : Site R3) := read u.u v • v.u - u.u

theorem slope_add (u v : Site R3) (Z : R3) (s : ℝ) :
    perp v (Z+s • u.u) = perp v Z + s • slope u v := by
  rw [perp,foot_add,perp,slope,smul_sub,smul_smul]
  abel

theorem slope_le (u v : Site R3) : ‖slope u v‖ ≤ ‖u.u-v.u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [slope,norm_sub_sq_real,norm_smul,v.unit,mul_one,Real.norm_eq_abs,sq_abs,
    norm_sub_sq_real,real_inner_smul_left,real_inner_comm,u.unit,v.unit,read]
  nlinarith only [sq_nonneg (inner ℝ u.u v.u - 1)]

theorem align (u v : Site R3) (h : ‖u.u-v.u‖ ≤ 1) :
    1/2 ≤ read u.u v ∧ read u.u v ≤ 1 := by
  have g := pow_le_pow_left₀ (norm_nonneg _) h 2
  have q := sq_nonneg ‖u.u-v.u‖
  rw [norm_sub_sq_real,v.unit,u.unit] at g q
  rw [read]
  constructor <;> linarith only [g,q]

namespace Sphere
variable (A : Sphere u)

theorem shift_perp (v : Site R3) (h : u.foot Z = Z) :
    perp v A.q = perp v Z + A.shift Z • slope u v :=
  congrArg (perp v) (A.base h) |>.trans (slope_add ..)

theorem shift_bound (v : Site R3) (h : u.foot Z = Z) :
    ‖perp v A.q‖ ≤ ‖perp v Z‖ + |A.shift Z| * ‖u.u-v.u‖ := by
  rw [A.shift_perp v h]
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (slope_le ..) (abs_nonneg _)

theorem shift_read (v : Site R3) (h : u.foot Z = Z) :
    inner ℝ A.n (perp v A.q) =
    inner ℝ A.n (perp v Z) + A.shift Z * read u.u v * read A.n v := by
  rw [A.shift_perp v h,inner_add_right,real_inner_smul_right,slope,
    inner_sub_right,real_inner_smul_right,real_inner_comm u.u A.n,A.orth,
    sub_zero,← mul_assoc]
  rfl

end Sphere

end
end Voronoi.Watch
