import Voronoi.Beacon.Effect

/-!
# One sign of the turn bounds the radius times the turn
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

theorem full (k : Tight u v d h) (w : ‖A.q-X.q‖ ≤ 10*d) :
    turn X A*h ≤ 200 * |inner ℝ A.n (perp v A.q)| := by
  linarith only [p.effect k w,p.tilted k,p.upper,
    abs_sub_abs_le_abs_sub (inner ℝ (A.n-X.n) (perp v X.q)) (inner ℝ A.n (perp v A.q)),
    abs_sub_comm (inner ℝ A.n (perp v A.q)) (inner ℝ (A.n-X.n) (perp v X.q))]

theorem forward (k : Tight u v d h) (w : ‖A.q-X.q‖ ≤ 10*d) (safe : A.Safe v)
    (z : |ε| = 1) (a : 0 ≤ ε * coord f (perp v X.q))
    (t : 0 ≤ ε*(coord f A.n - coord f X.n)) :
    A.r * turn X A ≤ 400*h := by
  have g : turn X A*h ≤ 200 * inner ℝ A.n (perp v A.q) := by
    linarith only [p.effect k w,p.ahead k z a t,p.upper,
      neg_le_abs (inner ℝ A.n (perp v A.q) - inner ℝ (A.n-X.n) (perp v X.q))]
  apply le_of_mul_le_mul_right _ p.ph
  linarith only [mul_le_mul_of_nonneg_left g A.pos.le,A.clear safe,
    sq_nonneg (A.r*read A.n v),pow_le_pow_left₀ (norm_nonneg _) (p.narrow_width k w) 2]

theorem behind (k : Tight u v d h) (w : ‖A.q-X.q‖ ≤ 10*d) (safe : A.Safe v)
    (z : |ε| = 1) (a : 0 ≤ ε * coord f (perp v X.q)) (b : X.r ≤ A.r) :
    ε * coord f A.n < ε * coord f X.n := by
  by_contra! deny
  have m := p.forward k w safe z a (by rwa [mul_sub,sub_nonneg])
  linarith only [p.far,mul_le_mul_of_nonneg_right b p.upper.le,mul_le_mul_of_nonneg_right m p.ph.le,
    pow_le_pow_left₀ p.ph.le p.less 2,sq_pos_of_pos p.pd]

end Shadow

end
end Voronoi.Beacon
