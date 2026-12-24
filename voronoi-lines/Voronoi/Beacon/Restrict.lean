import Voronoi.Beacon.Forward

/-!
# A change of far line forces a gap in spatial scales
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

theorem small (q : Shadow f A X w D B) (k : Tight u v d h) (l : Tight u w D B)
    (m : ‖A.q-X.q‖ ≤ 10*d) (n : ‖X.q-A.q‖ ≤ 10*D)
    (i : A.Safe v) (j : X.Safe w) (z : |ε| = 1)
    (a : 0 ≤ ε * coord f (perp v X.q)) (b : 0 ≤ ε * coord f (perp w A.q)) (r : X.r ≤ A.r) :
    X.r * turn X A ≤ 400*B := by
  have g : 0 ≤ ε*(coord f X.n - coord f A.n) := by
    rw [mul_sub]
    exact sub_nonneg.mpr (p.behind k m i z a r).le
  rw [reverse X A]
  exact q.forward l n j z b g

theorem separate (q : Shadow f A X w D B) (y : Tight u v d h ↔ Tight u w D B)
    (m : ‖A.q-X.q‖ ≤ 10*d) (n : ‖X.q-A.q‖ ≤ 10*D)
    (i : A.Safe v) (j : X.Safe w) (z : |ε| = 1)
    (a : 0 ≤ ε * coord f (perp v X.q)) (b : 0 ≤ ε * coord f (perp w A.q)) (r : X.r ≤ A.r) :
    10^16*X.r < A.r ∧ 10^20*d^2 ≤ h*B := by
  have k : Tight u v d h := by
    by_contra deny
    linarith only [p.wide deny m i,r,X.pos]
  have z₀ := p.small q k (y.mp k) m n i j z a b r
  have t := q.far
  rw [reverse A X] at t
  constructor
  · by_contra! deny
    linarith only [mul_le_mul_of_nonneg_right deny (mul_pos p.positive q.ph).le,
      t,mul_le_mul_of_nonneg_right z₀ q.ph.le,pow_le_pow_left₀ q.ph.le q.less 2,
      sq_pos_of_pos q.pd]
  linarith only [mul_le_mul_of_nonneg_right z₀ p.ph.le,p.far,sq_nonneg d]

end Shadow

end
end Voronoi.Beacon
