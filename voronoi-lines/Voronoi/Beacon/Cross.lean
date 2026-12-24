import Voronoi.Beacon.Swing

/-!
# Turns that cannot occur towards a larger sphere
-/

namespace Voronoi.Beacon

open Exponent Watch Propagation Steering
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}


namespace Shadow
variable (p : Shadow f X A v d h)
include p

theorem bounded (k : ¬ Tight u v d h) (w : ‖A.q-X.q‖ ≤ 10*d) (safe : A.Safe v) :
    A.r * |read A.n v| ≤ 10^9*d := by
  let z := A.r * |read A.n v|
  have a : z^2 ≤ (101*d)^2 + (10^8)*d*z := by
    unfold z
    linarith only [p.test w safe,mul_le_mul_of_nonneg_left (p.line k) A.pos.le,
      mul_nonneg p.pd.le (mul_nonneg A.pos.le (abs_nonneg (read A.n v)))]
  change z ≤ _
  by_contra! deny
  unfold z at a deny
  linarith only [a,mul_le_mul_of_nonneg_left deny.le p.pd.le,
    mul_le_mul_of_nonneg_left deny.le (mul_nonneg A.pos.le (abs_nonneg (read A.n v))),
    sq_pos_of_pos p.pd]

theorem wide (k : ¬ Tight u v d h) (w : ‖A.q-X.q‖ ≤ 10*d) (safe : A.Safe v) :
    10^5*A.r < X.r := by
  by_contra! deny
  linarith only [p.far,mul_le_mul_of_nonneg_right deny p.upper.le,
    mul_le_mul_of_nonneg_left (p.line k) A.pos.le,
    mul_le_mul_of_nonneg_left (p.bounded k w safe) p.pd.le,sq_pos_of_pos p.pd]

end Shadow

end
end Voronoi.Beacon
