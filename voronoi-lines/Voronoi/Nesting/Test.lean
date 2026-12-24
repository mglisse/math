import Voronoi.Nesting.Witness

/-!
# A station inequality for two contacts on one common line
-/

namespace Voronoi.Nesting

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
variable {f : Frame R3} {s₁ : Bool}
open Midpoints
variable {o : Bool}
open Rungs
variable {b₁ s₀ w ρ₀ : ℝ}

theorem radius (q : 0 < ρ₀) :
    ‖probe S i j x y ρ₀‖^2 ≤
        (‖slip S i j x y‖ + ρ₀ * |along S i x y|)^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos q,(S.L y).unit,mul_one]

theorem turn_error (q : 0 < ρ₀) :
    inner ℝ (normal S i x-normal S j x) (probe S i j x y ρ₀) ≤
      angle S i j x * (‖slip S i j x y‖ +
        ρ₀ * |along S i x y| * ‖(S.L y).u-(S.L x).u‖) := by
  have g : inner ℝ (normal S i x-normal S j x) ((S.L y).u-(S.L x).u) =
      inner ℝ (normal S i x-normal S j x) (S.L y).u := by
    rw [inner_sub_right,real_inner_comm (S.L x).u,inner_sub_right (S.L x).u,normal_orth,
      normal_orth,sub_self,sub_zero]
  have z := real_inner_le_norm (normal S i x-normal S j x)
    ((ρ₀*along S i x y) • ((S.L y).u-(S.L x).u))
  rw [real_inner_smul_right,g,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos q] at z
  rw [probe,inner_add_right,real_inner_smul_right,mul_add,ShortPairs.angle]
  exact add_le_add (real_inner_le_norm ..) z

theorem scalar (q : 0 < ρ₀) (h : b₁^2 ≤ L^2)
    (test : ρ₀*(L^2+2*(s+(ρ₀-1)*b₁)*b₁) ≤ (E+ρ₀*|b₁|)^2 + ρ₀*A) :
    2*s*b₁ + (ρ₀-1)*b₁^2 ≤ E^2/ρ₀ + 2*|b₁| *E + A := by
  apply le_of_mul_le_mul_left _ q
  conv_rhs => rw [mul_add,mul_add,mul_div_cancel₀ _ q.ne']
  rw [add_sq E, mul_pow, sq_abs] at test
  linarith only [test,mul_le_mul_of_nonneg_left h q.le]

/-- The second line may lose at the new mark. The error uses only
its old position and the change of normal on the common line. -/
theorem station (e : S.Hit i x y) (mj : j ∈ S.M) (mx : x ∈ j)
    (q : 0 < ρ₀) (m : ρ₀*S.r i = S.r j) :
    2*Travel.step S i j x*along S i x y + (ρ₀-1)*(along S i x y)^2 ≤
    ‖slip S i j x y‖^2/ρ₀ + 2*|along S i x y| *‖slip S i j x y‖ +
      2*S.r i*angle S i j x*(‖slip S i j x y‖ +
        ρ₀*|along S i x y| *‖(S.L y).u-(S.L x).u‖) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (short S i x y) 2
  rw [sq_abs] at h
  apply scalar q h
  rw [← old e]
  have z := turn_error (S:=S) (i:=i) (j:=j) (x:=x) (y:=y) q
  rw [inner_sub_left] at z
  have w := (outside (i:=i) (y:=y) mj mx).trans (radius q)
  rw [← m] at w
  linarith only [w,mul_le_mul_of_nonneg_left z (mul_pos q (S.positive_r _ e.mem)).le]

end
end Voronoi.Nesting
