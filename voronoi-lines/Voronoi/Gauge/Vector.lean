import Voronoi.Gauge.Normal

/-!
# How the reading of a second line changes on a normal circle
-/

namespace Voronoi.Gauge

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Watch Steering
variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}

theorem difference (u v : Site R3) (small : 4 * gap u v ≤ 1) :
    8*|inner ℝ u.u (v.u-u.u)| ≤ ‖v.u-u.u‖ := by
  rw [norm_sub_rev]
  change 8*|inner ℝ u.u (v.u-u.u)| ≤ gap u v
  have b : 0 ≤ gap u v := norm_nonneg _
  rw [show 8*|inner ℝ u.u (v.u-u.u)| = 4*|2*inner ℝ u.u (v.u-u.u)| by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring,Steering.axis,abs_neg,
    abs_of_nonneg (sq_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_right small b]

theorem direction (x : Cap f X) (a : Cap f A) (small : 4 * gap u v ≤ 1) :
    turn X A*gap u v ≤ 10*(|read X.n v|+|read A.n v|) := by
  have y := span x a (difference u v small)
  rw [inner_sub_right,inner_sub_right,real_inner_comm u.u X.n,real_inner_comm u.u A.n,
    X.orth,A.orth,sub_zero,sub_zero,norm_sub_rev v.u] at y
  exact y

theorem upper (x : Cap f X) (a : Cap f A) (small : 4 * gap u v ≤ 1) :
    turn X A*gap u v ≤ 10*(rate X v+rate A v) :=
  (direction x a small).trans (mul_le_mul_of_nonneg_left
    (add_le_add (abs_le_rate ..) (abs_le_rate ..)) (by norm_num))

theorem support (l : X.Tied v) :
    |inner ℝ X.n (perp v X.q)| ≤ X.len v*rate X v := by
  apply le_of_mul_le_mul_left _ X.pos
  have z := X.support l
  rw [mul_left_comm X.r,rate_mul]
  linarith only [z,sq_nonneg (X.len v)]

end
end Voronoi.Gauge
