import Voronoi.Lever.Signed

/-!
# Absorbing the quadratic error at the middle station
-/

namespace Voronoi.Lever

open Exponent Exponent.Count Nearest ContactOrder Watch Bearing
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T P O : R3}
variable {r s b U W B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}
variable {A E F : Sphere u}

theorem energy (w : 0 ≤ W) (x : 0 ≤ U) (a : 1/2 ≤ t) (b : t ≤ 1)
    (l : -s ≤ U/100+100*W) (small : B^2 ≤ |s| *U/100)
    (e : U^2+2*s*t*U ≤ (W+B)^2+40*W*U) :
    U^2 + |s| *U ≤ 8*W^2+1000*W*U := by
  linarith only [e,cost w x a b l,small,sq_nonneg (W-B),sq_nonneg U,
    mul_nonneg (abs_nonneg s) x,sq_nonneg W,mul_nonneg w x]

theorem limit (w : 0 ≤ W) (x : 0 ≤ U)
    (e : U^2+ |s| *U ≤ 8*W^2+1000*W*U) :
    U ≤ 2000*W ∧ |s| *U ≤ 10^7*W^2 := by
  have t : U ≤ 2000*W := by
    refine le_of_sq_le_sq ?_ (by positivity)
    linarith only [e,sq_nonneg (U-1000*W),mul_nonneg (abs_nonneg s) x,sq_nonneg W]
  exact ⟨t,by linarith only [e,sq_nonneg U,mul_le_mul_of_nonneg_left t w,sq_nonneg W]⟩

theorem shift (a : 0 < α) (t : 400*|s| ≤ r*α) (l : 0 ≤ L) (u : L ≤ 1)
    (p : α*L ≤ 4*b) : (|s| *L)^2 ≤ |s| *(r*b)/100 := by
  have z : 0 ≤ r := nonneg_of_mul_nonneg_left
    (by linarith only [t,abs_nonneg s] : 0 ≤ r*α) a
  exact slope le_rfl l u (by linarith only [mul_le_mul_of_nonneg_right t l,
    mul_le_mul_of_nonneg_left p z])

end
end Voronoi.Lever
