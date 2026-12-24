import Voronoi.Midpoints.Identity

/-!
# A bound for the full motion of the midpoint
-/

namespace Voronoi.Midpoints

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

theorem span (u : ‖U‖ = 1) (V : R3) :
    ‖V‖ ≤ ‖Height.h U V‖ + |inner ℝ U V| := by
  have v := norm_add_le (Height.h U V) (Height.z U V • U)
  rwa [Height.split,norm_smul,Real.norm_eq_abs,u,mul_one,Height.alt] at v

theorem projection (u : ‖U‖ = 1) (p : 2*‖Height.h U W‖ ≤ ‖W‖) (V : R3) :
    ‖V‖*‖W‖ ≤ 4*‖Height.h U V‖*‖W‖+2*|inner ℝ W V| := by
  have v := mul_le_mul_of_nonneg_right (span u V) (norm_nonneg W)
  have w := mul_le_mul_of_nonneg_right (span u W) (abs_nonneg (inner ℝ U V))
  have g : |inner ℝ U V| * |inner ℝ U W| ≤ |inner ℝ W V|+‖Height.h U V‖*‖W‖ := by
    have d := abs_real_inner_le_norm W (Height.h U V)
    rw [Height.horizontal,inner_sub_right,real_inner_smul_right,
      Height.alt,real_inner_comm U W,mul_comm ‖W‖] at d
    rw [← abs_mul,Height.horizontal,Height.alt]
    have e := abs_sub_abs_le_abs_sub (inner ℝ U V*inner ℝ U W) (inner ℝ W V)
    rw [abs_sub_comm] at e
    linarith only [d,e]
  have b := Height.z_bound u V
  rw [Height.alt] at b
  linarith only [v,w,g,mul_le_mul_of_nonneg_left b (norm_nonneg (Height.h U W)),
    mul_le_mul_of_nonneg_right p (norm_nonneg V)]

theorem transverse (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) :
    ‖Height.h (S.L x).u (motion S i j x y)‖ ≤ ‖side S i x y‖+‖side S j x y‖ := by
  have eq : motion S i j x y =
      (S.Q j y-S.Q j x)-(S.Q i y-S.Q i x)+(2:ℕ) • (S.Q j x-S.Q i x) := by
    unfold motion
    abel
  have zero : Height.h (S.L x).u (S.Q j x-S.Q i x) = 0 := by
    rw [Stations.projected S i]
    simp [Sample.Q,Site.residual,Site.foot]
  rw [eq,map_add,map_nsmul,zero,smul_zero,add_zero,map_sub,Stations.projected S j,
    Stations.projected S i,add_comm]
  exact norm_sub_le ..

end
end Voronoi.Midpoints
