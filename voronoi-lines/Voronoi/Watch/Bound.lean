import Voronoi.Watch.Error

/-!
# Two possible one-sided bounds, including a forced motion
-/

namespace Voronoi.Watch

open Exponent Exponent.Count Nearest ContactOrder
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T U P : R3}
variable {r s b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}

variable {A : Sphere u}

namespace Control
variable (c : Control A v Z B L ε)
include c

theorem upper (h : B+|A.shift Z| ≤ 1000*A.r*L)
    (low : -(1000*B*|read A.n v|) ≤ inner ℝ A.n (perp v Z)) :
    ε*A.shift Z ≤ 10^4 * B := by
  by_contra! p
  have x := c.error h
  have z : 0 < ε*A.shift Z := lt_trans (mul_pos (by norm_num) c.length) p
  rw [abs_of_pos z] at x
  have a := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left c.cos.1 z.le) c.nonzero.le
  linarith only [x,a,low,mul_lt_mul_of_pos_right p c.nonzero,
    mul_pos c.length c.nonzero]

theorem strong (h : B+|A.shift Z| ≤ 1000*A.r*L)
    (low : B*|read A.n v| ≤ 1000*inner ℝ A.n (perp v Z)) :
    ε*A.shift Z ≤ -(B/2000) := by
  by_contra! p
  have x := c.error h
  have a := c.cos
  have b := mul_pos c.length c.nonzero
  rcases le_total 0 (ε*A.shift Z) with z|z
  · rw [abs_of_nonneg z] at x
    have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a.1 z) c.nonzero.le
    linarith only [x,t,b,low,mul_nonneg z c.nonzero.le]
  rw [abs_of_nonpos z] at x
  have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left a.2 z) c.nonzero.le
  linarith only [x,t,b,low,mul_lt_mul_of_pos_right p c.nonzero]

end Control

end
end Voronoi.Watch
