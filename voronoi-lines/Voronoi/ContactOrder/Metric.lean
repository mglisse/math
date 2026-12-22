import Voronoi.ContactOrder.Turns
import Voronoi.Exponent.ThinContacts

/-!
# Lengths in a chart adapted to one chord band
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
open Height
variable {B : Scale R3} {X Y N T : R3}

theorem physical_le (B : Scale R3) (X : R3) : ‖X‖ ≤ ‖B.chart X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [normSq B.unit X,normSq B.unit (B.chart X),Scale.chart_z,Scale.chart_h,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr B.pos),← div_eq_inv_mul]
  have z : ‖Height.h B.N X‖ ≤ ‖Height.h B.N X‖ / B.D := by
    rw [le_div_iff₀ B.pos]
    exact mul_le_of_le_one_right (norm_nonneg _) B.small
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) z 2) le_rfl

theorem chart_le (B : Scale R3) (X : R3) : B.D*‖B.chart X‖ ≤ ‖X‖ := by
  rw [Scale.chart,ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr B.pos),← mul_assoc,mul_inv_cancel₀ B.pos.ne',one_mul]
  exact B.contract X

theorem axial (B : Scale R3) : B.chart B.N = B.N := by
  have n : Height.z B.N B.N = 1 := by rw [alt,real_inner_self_eq_norm_sq,B.unit,one_pow]
  rw [chart_split,horizontal,n,one_smul,sub_self,smul_zero,zero_add]

theorem near_normal (d : ‖N-B.N‖ ≤ K*B.D) : ‖B.chart N‖ ≤ 1+K := by
  have x := (chart_le B _).trans d
  rw [map_sub,axial,mul_comm K] at x
  have t := norm_sub_norm_le (B.chart N) B.N
  rw [B.unit] at t
  linarith only [t,le_of_mul_le_mul_left x B.pos]

theorem norm_by_parts (n : ‖N‖ = 1) (X) :
    ‖X‖ ≤ ‖Height.h N X‖ + |Height.z N X| := by
  have t := norm_add_le (Height.h N X) (Height.z N X • N)
  rwa [Height.split,norm_smul,Real.norm_eq_abs,n,mul_one] at t

theorem radius_lip (a : i ∈ S.M) (c : j ∈ S.M) (p : x ∈ i) (w : x ∈ j) :
    |S.r j-S.r i| ≤ ‖S.X j-S.X i‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs]
  have h := invariant c a w p
  linarith only [h,sq_nonneg ‖S.Q j x-S.Q i x‖,mul_nonneg
    (mul_pos (S.positive_r _ c) (S.positive_r _ a)).le (sq_nonneg ‖normal S j x-normal S i x‖)]

theorem change_alt (unit : ‖N‖ = 1) (x : ‖X‖ ≤ t) (w : ‖Y‖ ≤ t) :
    |Height.z N X-Height.z N Y| ≤ 2*t := by
  rw [← map_sub]
  exact (z_bound unit _).trans ((norm_sub_le _ _).trans ((add_le_add x w).trans_eq (two_mul _).symm))

end
end Voronoi.ContactOrder
