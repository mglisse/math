import Voronoi.Watch.Support

/-!
# Absorbing the square of a transverse distance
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

theorem square (h : B+|s| ≤ 1000*A.r*L) :
    10^9 * (‖perp v Z‖ + |s| * ‖u.u-v.u‖)^2 ≤ A.r*(B+|s|)*|read A.n v| := by
  obtain ⟨l,r⟩ := c.sum s
  have t := mul_le_mul (l.trans h) r
    (mul_nonneg (by positivity) c.angle.le) (by have := A.pos; have := c.angle; positivity)
  apply le_of_mul_le_mul_right _ c.angle
  linarith only [t]

theorem error (h : B+|A.shift Z| ≤ 1000*A.r*L) :
    10^9 * ((ε*A.shift Z)*read u.u v * |read A.n v| + inner ℝ A.n (perp v Z)) ≤
      (B+|ε*A.shift Z|) * |read A.n v| := by
  have m := A.point c.safe c.base
  rw [c.reading] at m
  rw [c.signed]
  apply le_of_mul_le_mul_left _ A.pos
  have l := mul_nonneg A.pos.le (show 0 ≤ B+|A.shift Z| from
    add_nonneg c.length.le (abs_nonneg _))
  linarith only [m,c.square h,mul_nonneg l (abs_nonneg (read A.n v))]

end Control

end
end Voronoi.Watch
