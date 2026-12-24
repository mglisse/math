import Voronoi.Steering.Width

/-!
# A large allowance forces the two offsets to face opposite ways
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


theorem contribution :
    length X v G K * K = X.len v * K + G := by
  rw [length,add_mul,div_mul_cancel₀ _ s.positive.ne']

theorem field (p : Pair X Y G) (l : 10^6 * X.len v ≤ length X v G K) :
    length X v G K * K ≤ 2*‖perp v X.q‖ ∧
    10^4 * X.len v * K ≤ ‖perp v X.q‖ ∧
    100 * ‖perp v X.q + perp u Y.q‖ ≤ ‖perp v X.q‖ := by
  have a := mul_le_mul_of_nonneg_right l s.positive.le
  have b := mul_le_mul_of_nonneg_left s.covers s.chord.le
  have g := X.reverse_offset Y p.center
  change _ ≤ 2 * X.len v * gap u v at g
  refine ⟨?_,?_,?_⟩ <;> linarith only [s.contribution,p.almost,g,a,b,mul_pos s.chord s.positive]

theorem slant (l : 10^4 * X.len v * K ≤ ‖perp v X.q‖)
    (r : rate X v ≤ 100 * K) : 4*|inner ℝ X.n (perp v X.q)| ≤ ‖perp v X.q‖ := by
  have a := mul_le_mul_of_nonneg_left r X.pos.le
  rw [rate_mul] at a
  apply le_of_mul_le_mul_left _ X.pos
  linarith only [X.support s.tie,mul_le_mul_of_nonneg_right a s.chord.le,
    mul_le_mul_of_nonneg_left l X.pos.le,mul_nonneg X.pos.le (norm_nonneg (perp v X.q))]

theorem off : 8*|inner ℝ u.u (perp v X.q)| ≤ ‖perp v X.q‖ := by
  have a := abs_real_inner_le_norm (u.u-v.u) (perp v X.q)
  rw [inner_sub_left,perp_orth,sub_zero] at a
  have g : 8 * gap u v ≤ 1 := by linarith only [s.covers,s.small,s.positive]
  unfold gap at g
  linarith only [a,mul_le_mul_of_nonneg_right g (norm_nonneg (perp v X.q))]

end Scale

end
end Voronoi.Steering
