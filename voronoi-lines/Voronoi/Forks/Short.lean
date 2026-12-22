import Voronoi.Forks.Fresh
import Voronoi.Returns.Station

/-!
# Length of a returning pair at the larger diameter
-/

namespace Voronoi.Forks

open Finset Exponent Exponent.Count Nearest ContactOrder Paths
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k : Finset S.label} {x y : S.label}
variable {a t : Finset S.label → ℝ} {K : ℝ}

/-- A nearby return of a pair from a very thin mark yields a
short chord unless the new radius is large on the scale of that mark. -/
theorem returning (p : Measurements S a t) (u : S.Hit i x y) (v : S.Hit j x y)
    (b : Below S.Q S.d t i j) :
    ‖S.Q j y-S.Q j x‖ ≤ (1/1024:ℝ)*S.d j + 6*a i*S.r j := by
  have e := b.apart (a i) (a j) (p.size _ u.mem) (p.size _ v.mem)
  have f : a j ≤ 1 := by
    apply le_of_mul_le_mul_left _ (p.pt _ v.mem)
    rw [← p.size _ v.mem,mul_one]
    exact lower p v.mem
  have vx := Drift.transverse p u.mem u.left u.right (normal S j x) (normal_orth S j x)
  rw [norm_normal v.mem v.left,mul_one] at vx
  have r := Returns.station_projection p u j
  have w := mul_le_mul_of_nonneg_left (b.near _ u.left _ v.left) (p.pa _ u.mem).le
  have q : ‖(S.L y).residual (S.Q j x)‖ ≤ (1/1024:ℝ)*S.d j := by
    linarith only [r,w,S.positive_d _ v.mem,mul_nonneg (p.pa _ u.mem).le b.di.le,
      mul_le_mul_of_nonneg_right (e.trans f) (S.positive_d _ v.mem).le]
  apply (Returns.chord_length v.mem x y).trans
  rw [mul_comm (6*a i)]
  exact add_le_add q (mul_le_mul_of_nonneg_left vx (S.positive_r _ v.mem).le)

theorem large_radius (p : Measurements S a t) (u : S.Hit i x y) (v : S.Hit j x y)
    (b : Below S.Q S.d t i j) (h : S.d j ≤ 100*‖S.Q j y-S.Q j x‖) :
    t i*S.d j ≤ 1024*S.d i*S.r j := by
  have l : S.d j ≤ 1024*a i*S.r j := by
    linarith only [h,returning p u v b,S.positive_d _ v.mem]
  rw [p.size _ u.mem]
  linarith only [mul_le_mul_of_nonneg_left l (p.pt _ u.mem).le]

theorem short (p : Measurements S a t) (u : S.Hit i x y) (v : S.Hit j x y)
    (b : Below S.Q S.d t i j) (h : S.r j ≤ t i) :
    400*‖S.Q j y-S.Q j x‖ < S.d j := by
  have e := mul_le_mul_of_nonneg_left h (p.pa _ u.mem).le
  linarith only [returning p u v b,e,p.size _ u.mem,b.grows,b.di]

end
end Voronoi.Forks
