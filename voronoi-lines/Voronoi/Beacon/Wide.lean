import Voronoi.Beacon.Cross

/-!
# Large direction gaps on both observations of one pair
-/

namespace Voronoi.Beacon

open Exponent Watch Propagation Steering
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}


theorem reverse (A X : Sphere u) : turn A X = turn X A := norm_sub_rev ..

namespace Shadow
variable (p : Shadow f X A v d h)
include p

theorem distinct (q : Shadow f A X v D B) (k : ¬ Tight u v d h) (l : ¬ Tight u v D B) :
    False := by
  have t := (mul_le_mul_of_nonneg_left (abs_le_rate A v)
    (show (0:ℝ) ≤ 10^15 by norm_num)).trans (q.power l)
  rw [reverse A X] at t
  have a : 0 < gap u v := by
    have m : h ≤ 10^6 * d * gap u v := le_of_not_ge k
    exact pos_of_mul_pos_right (p.ph.trans_le m) (mul_nonneg (by norm_num) p.pd.le)
  linarith only [t,p.reading k,mul_pos a p.positive]

end Shadow

end
end Voronoi.Beacon
