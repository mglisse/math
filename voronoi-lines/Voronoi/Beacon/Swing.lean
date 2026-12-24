import Voronoi.Beacon.Directions

/-!
# The cost of testing the whole far line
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

omit p in
theorem travel (w : ‖A.q-X.q‖ ≤ 10*d) : |A.shift X.q| ≤ 10*d := by
  rw [A.shift_norm X.onLine]
  exact w

theorem drift (w : ‖A.q-X.q‖ ≤ 10*d) :
    ‖perp v X.q‖ + |A.shift X.q| * gap u v ≤ 101*h := by
  linarith only [p.width,p.swing,
    mul_le_mul_of_nonneg_right (travel w) (show 0 ≤ gap u v from norm_nonneg _)]

theorem moved (w : ‖A.q-X.q‖ ≤ 10*d) : ‖perp v A.q‖ ≤ 101*h :=
  (A.shift_bound v X.onLine).trans (p.drift w)

theorem bilinear :
    X.len v ^ 2 / X.r + ‖A.n-X.n‖*‖perp v X.q‖ ≤ 2*(turn X A*h) := by
  change _ + turn X A*_ ≤ _
  linarith only [p.cost,p.upper,mul_le_mul_of_nonneg_left p.width p.positive.le]

theorem test (w : ‖A.q-X.q‖ ≤ 10*d) (safe : A.Safe v) :
    (A.r*|read A.n v|)^2 ≤ (101*d)^2 + 4*(A.r*turn X A*h) +
      20*d*(A.r*|read A.n v|) := by
  rw [mul_pow,sq_abs,← mul_pow]
  have z : 0 ≤ ‖perp v X.q‖ + |A.shift X.q| * gap u v :=
    add_nonneg (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have b := pow_le_pow_left₀ z ((p.drift w).trans
    (mul_le_mul_of_nonneg_left p.less (by norm_num))) 2
  unfold gap at b
  linarith only [A.obstacle X p.tie safe,b,mul_le_mul_of_nonneg_left p.bilinear A.pos.le,
    mul_le_mul_of_nonneg_right (travel w) (mul_nonneg A.pos.le (abs_nonneg (read A.n v)))]

end Shadow

end
end Voronoi.Beacon
