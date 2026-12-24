import Voronoi.Watch.Chord

/-!
# A signed station change with a small quadratic error
-/

namespace Voronoi.Watch

open Exponent Exponent.Count Nearest ContactOrder
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T U P : R3}
variable {r s b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}

/-- L is an angular scale. B is a length in the station coordinate.
The bounds are invariant under changes of length units. -/
structure Control (A : Sphere u) (v : Site R3) (Z : R3) (B L ε : ℝ) : Prop where
  base : u.foot Z = Z
  safe : A.Safe v
  length : 0 < B
  angle : 0 < L
  sign : |ε| = 1
  nonzero : 0 < |read A.n v|
  reading : read A.n v = ε * |read A.n v|
  gap : 10^16 * ‖u.u-v.u‖ ≤ 1
  width : 10^16 * ‖perp v Z‖ ≤ B
  slope : ‖u.u-v.u‖ * L ≤ 10^4 * |read A.n v|
  ratio : ‖perp v Z‖ * L ≤ 10^4 * B * |read A.n v|

variable {A : Sphere u}

namespace Control
variable (c : Control A v Z B L ε)
include c

theorem signed : |ε*A.shift Z| = |A.shift Z| := by
  rw [abs_mul,c.sign,one_mul]

theorem cos : 1/2 ≤ read u.u v ∧ read u.u v ≤ 1 :=
  align u v (by linarith only [c.gap])

theorem sum (s : ℝ) :
    10^16 * (‖perp v Z‖ + |s| * ‖u.u-v.u‖) ≤ B+|s| ∧
    (‖perp v Z‖ + |s| * ‖u.u-v.u‖)*L ≤ 10^4 * (B+|s|) * |read A.n v| := by
  constructor
  · linarith only [c.width,mul_le_mul_of_nonneg_left c.gap (abs_nonneg s)]
  · linarith only [c.ratio,mul_le_mul_of_nonneg_left c.slope (abs_nonneg s)]

end Control

end
end Voronoi.Watch
