import Voronoi.Axial.Contest
import Voronoi.Exponent.Axes

/-!
# Turning the axis to one of the tested lines
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

open Set
variable {f g : Frame R3} {i j k l a b c d : Site R3}
variable {O P Q u v w p q z X Y Z V : R3}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n : ℕ} {l₀ z₀ : Fin n → ℝ}

open Submodule

theorem reflected (z : R3) (hz : 1 ≤ ‖z‖) (w : R3) :
    ‖(ℝ ∙ z)ᗮ.reflection w - w‖ ≤ 2*|inner ℝ z w| := by
  rw [reflection_orthogonal_apply,reflection_singleton_apply]
  have h : 0 < ‖z‖ := zero_lt_one.trans_le hz
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  rw [show -(2 • ((inner ℝ z w / ‖z‖^2) • z) - w) - w =
      -((2*(inner ℝ z w / ‖z‖^2)) • z) by module]
  rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg (sq_nonneg ‖z‖)]
  field_simp
  nlinarith only [hz,abs_nonneg (inner ℝ z w)]

/-- The change in the vertical is on the small tilt scale. -/
theorem rotate (near : ‖i.u-f.e‖ ≤ δ) (small : δ ≤ 1) :
    ∃ g : Frame R3, g.e = i.u ∧ ‖g.N-f.N‖ ≤ 2*|inner ℝ i.u f.N| ∧ ‖g.T-f.T‖ ≤ 2*δ := by
  let z := -f.e-i.u
  let R := (ℝ ∙ z)ᗮ.reflection
  have high : 1 ≤ ‖z‖ := by
    have d := norm_sub_le (i.u-f.e) (f.e+i.u)
    rw [show (i.u-f.e)-(f.e+i.u) = -((2:ℝ) • f.e) by module,norm_neg,norm_smul,
      Real.norm_eq_abs,f.norme,abs_of_pos (by norm_num : (0:ℝ) < 2)] at d
    rw [show z = -(f.e+i.u) by unfold z; module,norm_neg]
    linarith only [d,near,small]
  refine ⟨f.flip.map R,reflection_sub (f.flip.norme.trans i.unit.symm),?_,?_⟩
  · have a := reflected z high f.N
    rw [show inner ℝ z f.N = -inner ℝ i.u f.N by simp [z,inner_sub_left],abs_neg] at a
    exact a
  · have b := reflected z high f.T
    rw [show inner ℝ z f.T = -inner ℝ i.u f.T by simp [z,inner_sub_left],abs_neg] at b
    have c := abs_real_inner_le_norm (i.u-f.e) f.T
    rw [inner_sub_left,f.eT,sub_zero,f.normT,mul_one] at c
    change ‖R f.T-f.T‖ ≤ _
    exact b.trans (mul_le_mul_of_nonneg_left (c.trans near) (by norm_num))

end
end Voronoi.Axial
