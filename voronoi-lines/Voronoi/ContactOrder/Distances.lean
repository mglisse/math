import Voronoi.ContactOrder.Narrow

/-!
# Measuring the annuli in chart coordinates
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

namespace Narrow
variable (u : Narrow P H L η B)
include u

theorem radius (v : e ∈ H) (k) :
    |P.r1 e k-P.r0 e| ≤ ‖B.chart (P.X e k-P.Y e)‖ :=
  (radius_lip (u.core _ v).mem (u.outer _ v k).mem
    ((u.core _ v).inc false) ((u.outer _ v k).inc false)).trans (physical_le _ _)

theorem upper (v : e ∈ H) (k a) :
    B.D*‖B.chart (P.X e k-P.Y e)‖ ≤ 51 * ‖P.V e k a‖ := by
  have t := mul_le_mul_of_nonneg_left (u.low _ v) (abs_nonneg (P.r1 e k-P.r0 e))
  have p := u.radius_gap v k a
  rw [P.travel e k a,map_add,map_smul]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) B.pos.le)
  rw [norm_smul,Real.norm_eq_abs]
  linarith only [chart_le B (P.V e k a),t,p,
    mul_le_mul_of_nonneg_left (u.view v a) (mul_nonneg B.pos.le (abs_nonneg (P.r1 e k-P.r0 e)))]

theorem slant (v : e ∈ H) (k a) :
    |Height.z B.N (P.V e k a)| ≤ 17 * B.D * ‖P.V e k a‖ := by
  have f := abs_real_inner_le_norm (P.N e a-B.N) (P.V e k a)
  rw [inner_sub_left,real_inner_comm (P.V e k a)] at f
  have small : ‖P.V e k a‖ ≤ 8*B.D :=
    (u.reach v v k a).trans ((mul_le_of_le_one_left (u.positive v).le u.small).trans (u.high _ v))
  have g := f.trans (mul_le_mul_of_nonneg_right (u.vertical _ v a) (norm_nonneg _))
  have l := u.alt_move v k a
  rw [alt,abs_le]
  constructor <;> linarith only [(abs_le.mp g).1,(abs_le.mp g).2,
    (abs_le.mp l).1,(abs_le.mp l).2,mul_le_mul_of_nonneg_right small (norm_nonneg (P.V e k a))]

theorem lower (v : e ∈ H) (k a) :
    ‖P.V e k a‖ ≤ 45*B.D*‖B.chart (P.X e k-P.Y e)‖ := by
  have t := u.radius v k
  have l : ‖P.V e k a‖ ≤ 2*‖B.chart (P.X e k-P.Y e)‖ := by
    conv => lhs; rw [P.V_eq]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,u.unit v,mul_one,two_mul]
    exact add_le_add (physical_le B _) t
  have x : ‖B.chart (P.V e k a)‖ ≤ 11*‖B.chart (P.X e k-P.Y e)‖ := by
    rw [P.V_eq,map_sub B.chart (P.X e k-P.Y e),map_smul]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    linarith only [mul_le_mul t (u.view v a) (norm_nonneg _) (norm_nonneg _)]
  linarith only [norm_by_parts B.unit (P.V e k a),u.slant v k a,
    (div_le_iff₀ B.pos).mp (B.chart_low (P.V e k a)),
    mul_le_mul_of_nonneg_left l B.pos.le,mul_le_mul_of_nonneg_left x B.pos.le]

theorem length_bounds (v : e ∈ H) (k) :
    P.A.lo k/(45*B.D) ≤ ‖S.Y B (P.next e k)-S.Y B (P.base e)‖ ∧
    ‖S.Y B (P.next e k)-S.Y B (P.base e)‖ ≤ 51*P.A.hi k/B.D := by
  have p := B.pos
  rw [Sample.Y,Sample.Y,← map_sub,div_le_iff₀ (by positivity),le_div_iff₀ p]
  change P.A.lo k ≤ ‖B.chart (P.X e k-P.Y e)‖ * (45*B.D) ∧
    ‖B.chart (P.X e k-P.Y e)‖ * B.D ≤ 51*P.A.hi k
  obtain ⟨l,r⟩ := u.length _ v k false
  exact ⟨by linarith only [l,u.lower v k false],by linarith only [r,u.upper v k false]⟩

end Narrow
end
end Voronoi.ContactOrder
