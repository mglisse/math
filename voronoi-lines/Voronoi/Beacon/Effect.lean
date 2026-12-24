import Voronoi.Beacon.Tight

/-!
# Reading the perpendicular at the second station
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

theorem narrow_width (k : Tight u v d h) (w : ‖A.q-X.q‖ ≤ 10*d) :
    ‖perp v A.q‖ ≤ 2*h := by
  apply (A.shift_bound v X.onLine).trans
  change _ + _ * gap u v ≤ _
  unfold Tight at k
  linarith only [p.width,k,p.ph,
    mul_le_mul_of_nonneg_right (travel w) (show 0 ≤ gap u v from norm_nonneg _)]

theorem skew (k : Tight u v d h) :
    10^5*d*|read A.n v| ≤ turn X A*h := by
  have a : |read A.n v| ≤ |read X.n v| + turn X A * gap u v := by
    linarith only [abs_sub_abs_le_abs_sub (read A.n v) (read X.n v),delta X A v]
  unfold Tight at k
  linarith only [p.old,p.upper,mul_le_mul_of_nonneg_left a p.pd.le,
    mul_le_mul_of_nonneg_left k p.positive.le]

theorem effect (k : Tight u v d h) (w : ‖A.q-X.q‖ ≤ 10*d) :
    1000*|inner ℝ A.n (perp v A.q) - inner ℝ (A.n-X.n) (perp v X.q)| ≤ turn X A*h := by
  have r : |read u.u v| ≤ 1 := by
    simpa only [u.unit,v.unit,one_mul] using abs_real_inner_le_norm u.u v.u
  have b := mul_le_mul_of_nonneg_left r (abs_nonneg (A.shift X.q))
  have g : |A.shift X.q| * |read u.u v| ≤ 10*d := by
    rw [mul_one] at b
    exact b.trans (travel w)
  rw [A.shift_read v X.onLine,inner_sub_left,show ∀ x y z : ℝ, x+y-(x-z)=y+z by intros; ring]
  have z := abs_add_le (A.shift X.q * read u.u v * read A.n v) (inner ℝ X.n (perp v X.q))
  rw [abs_mul,abs_mul] at z
  linarith only [p.own,p.skew k,p.upper,z,
    mul_le_mul_of_nonneg_right g (abs_nonneg (read A.n v))]

end Shadow

end
end Voronoi.Beacon
