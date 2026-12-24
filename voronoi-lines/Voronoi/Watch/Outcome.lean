import Voronoi.Watch.Input
import Voronoi.Watch.Sample

/-!
# One-sided station bounds and the obstacle inequality
-/

namespace Voronoi.Watch

open Exponent Exponent.Count Nearest ContactOrder
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T U P : R3}
variable {r s b B G D d h R L K σ ξ α ε δ γ η ρ : ℝ}

variable {X₀ A : Sphere u}

namespace Input
variable (c : Input X₀ v B L D) (t : Turn X₀ A v L D ε)
include c t

theorem upper (room : B + |A.shift X₀.q| ≤ 1000*A.r*L) :
    ε*A.shift X₀.q ≤ 10^4 * B := by
  refine test (c.control t) c.tie c.short (c.rate_le t) ?_ room
  have g := mul_le_mul_of_nonneg_right t.step (norm_nonneg (perp v X₀.q))
  linarith only [g,c.ratio,mul_le_mul_of_nonneg_left (t.large c.dist) c.length.le,
    mul_pos c.length c.dist]

theorem strong (p : 10^6 * X₀.len v ≤ B) (k : |read A.n v| ≤ 3 * D)
    (d : B * D ≤ 32 * inner ℝ (A.n-X₀.n) (perp v X₀.q))
    (room : B + |A.shift X₀.q| ≤ 1000*A.r*L) :
    ε*A.shift X₀.q ≤ -(B/2000) := by
  refine gain (c.control t) c.tie p (c.rate_le t) ?_ room
  linarith only [d,mul_le_mul_of_nonneg_left k c.length.le,mul_pos c.length c.dist]

end Input

end
end Voronoi.Watch
