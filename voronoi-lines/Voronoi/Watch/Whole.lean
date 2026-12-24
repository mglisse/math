import Voronoi.Watch.Balance
import Voronoi.Watch.Shift

/-!
# Testing the entire losing line at a displaced station
-/

namespace Voronoi.Watch

open Exponent Exponent.Count Nearest ContactOrder
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T U P : R3}
variable {r s b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}

theorem reading (N T P : R3) :
    |inner ℝ N P - inner ℝ T P| ≤ ‖N-T‖*‖P‖ := by
  rw [← inner_sub_left]
  exact abs_real_inner_le_norm ..

theorem reading_le (N T P : R3) :
    |inner ℝ N P| ≤ |inner ℝ T P| + ‖N-T‖*‖P‖ := by
  rw [add_comm]
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (reading N T P))

namespace Sphere
variable (A : Sphere u)

theorem whole (h : A.Safe v) (z : u.foot Z = Z) :
    (A.r*read A.n v)^2 + 2*A.shift Z * read u.u v * (A.r*read A.n v) ≤
      (‖perp v Z‖+|A.shift Z| *‖u.u-v.u‖)^2 - 2*A.r*inner ℝ A.n (perp v Z) := by
  have b := A.clear h
  rw [A.shift_read v z] at b
  linarith only [b,pow_le_pow_left₀ (norm_nonneg _) (A.shift_bound v z) 2]

theorem point (h : A.Safe v) (z : u.foot Z = Z) :
    2*A.r*(A.shift Z * read u.u v * read A.n v + inner ℝ A.n (perp v Z)) ≤
      (‖perp v Z‖+|A.shift Z| *‖u.u-v.u‖)^2 := by
  linarith only [A.whole h z,sq_nonneg (A.r*read A.n v)]

theorem change (v : Site R3) (Y : Sphere u) :
    |read A.n v - read Y.n v| ≤ ‖A.n - Y.n‖ * ‖u.u-v.u‖ := by
  have t := abs_real_inner_le_norm (A.n-Y.n) (v.u-u.u)
  rw [inner_sub_right,inner_sub_left,inner_sub_left,real_inner_comm u.u A.n,
    real_inner_comm u.u Y.n,A.orth,Y.orth,sub_zero,sub_zero,norm_sub_rev v.u] at t
  exact t

end Sphere

end
end Voronoi.Watch
