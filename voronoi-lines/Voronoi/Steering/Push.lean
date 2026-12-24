import Voronoi.Steering.Stable

/-!
# A sufficient test for the stronger station conclusion
-/

namespace Voronoi.Steering

open Exponent Watch Propagation
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}

namespace Scale
variable (s : Scale X v G K)
include s


theorem force (x : Cap f X) (a : Cap f A)
    (wide : 10^6 * X.len v ≤ length X v G K)
    (actual : length X v G K * K ≤ 2*‖perp v X.q‖)
    (direction : Faces f (perp v X.q) γ)
    (turns : 0 ≤ γ*(coord f A.n - coord f X.n))
    (big : rate X v ≤ 6*K*turn X A) :
    Push X A v (length X v G K) (value X A v K) := by
  refine ⟨wide,by linarith only [s.upper A,s.large A],?_⟩
  have t := projection x a direction.1 turns direction
  rw [← sq,← sq_abs,direction.1,one_pow,one_mul] at t
  have n : 0 ≤ turn X A := norm_nonneg _
  have g : value X A v K ≤ 6*K*turn X A := max_le big
    (by linarith only [mul_nonneg s.positive.le n])
  linarith only [mul_le_mul_of_nonneg_left g s.pos.le,
    mul_le_mul_of_nonneg_right actual n,t,mul_nonneg n (norm_nonneg (perp v X.q))]

end Scale

theorem Stable.big (s : Stable X v α) (h : α ≤ 3 * turn X A) :
    rate X v ≤ 6*slope X v α*turn X A := by
  linarith only [mul_le_mul_of_nonneg_left h s.ps.le,s.identity]

end
end Voronoi.Steering
