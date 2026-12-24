import Voronoi.Beacon.Ray

/-!
# A large turn at a nearby station
-/

namespace Voronoi.Beacon

open Exponent Watch Propagation Steering
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}


structure Shadow (f : Frame R3) (X A : Sphere u) (v : Site R3) (d h : ℝ)
    : Prop extends Ray X v d h where
  start : Cap f X
  finish : Cap f A
  far : 10^26*d^2 ≤ X.r*turn X A*h

namespace Shadow
variable (p : Shadow f X A v d h)
include p

theorem positive : 0 < turn X A :=
  pos_of_mul_pos_right (pos_of_mul_pos_left
    ((mul_pos (by norm_num) (sq_pos_of_pos p.pd)).trans_le p.far) p.ph.le) X.pos.le

theorem cost : 10^20 * (X.len v ^ 2 / X.r) ≤ turn X A*h := by
  rw [← mul_div_assoc,div_le_iff₀ X.pos]
  linarith only [p.far,pow_le_pow_left₀ (show 0 ≤ X.len v from norm_nonneg _) p.len 2,
    sq_nonneg d]

theorem own : 10^20 * |inner ℝ X.n (perp v X.q)| ≤ turn X A*h := by
  apply le_of_mul_le_mul_left _ X.pos
  have z := X.support p.tie
  linarith only [z,pow_le_pow_left₀ (show 0 ≤ X.len v from norm_nonneg _) p.len 2,
    p.far,sq_nonneg d]

theorem old : 10^20*d*|read X.n v| ≤ turn X A*h := by
  apply le_of_mul_le_mul_left _ X.pos
  linarith only [mul_le_mul_of_nonneg_left ((X.read_le v).trans p.len) p.pd.le,
    p.far,sq_nonneg d]

theorem upper : 0 < turn X A*h := mul_pos p.positive p.ph

end Shadow

end
end Voronoi.Beacon
