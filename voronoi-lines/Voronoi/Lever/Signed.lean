import Voronoi.Bearing.Bound
import Voronoi.Watch.Chord

/-!
# Signed station displacement in the long comparison
-/

namespace Voronoi.Lever

open Exponent Exponent.Count Nearest ContactOrder Watch Bearing
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T P O : R3}
variable {r s b U W B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}
variable {A E F : Sphere u}

theorem eq_abs (h : |ε| = 1) (t : 0 ≤ ε*s) : ε*s = |s| := by
  rw [← abs_of_nonneg t,abs_mul,h,one_mul]

theorem signed_sq (h : |ε| = 1) : ε^2 = 1 := by rw [← sq_abs,h,one_pow]

theorem mixed (h : |ε| = 1) (s r : ℝ) : ε*s * (ε*r) = s*r := by
  rw [mul_mul_mul_comm,← sq,signed_sq h,one_mul]

theorem slope (t : |s| ≤ K) (l : 0 ≤ L) (u : L ≤ 1)
    (b : 400*K*L ≤ 4*U) : (|s| *L)^2 ≤ |s| *U/100 := by
  have v : |s| *L ≤ U/100 := by linarith only [b,mul_le_mul_of_nonneg_right t l]
  have z : |s| *L ≤ |s| := mul_le_of_le_one_right (abs_nonneg _) u
  linarith only [mul_le_mul z v (mul_nonneg (abs_nonneg _) l) (abs_nonneg s)]

theorem cost (w : 0 ≤ W) (x : 0 ≤ U) (a : 1/2 ≤ t) (b : t ≤ 1)
    (l : -s ≤ U/100+100*W) :
    |s| *U-4*(U/100+100*W)*U ≤ 2*s*t*U := by
  apply le_of_sub_nonpos
  rcases le_total 0 s with p|p
  · rw [abs_of_nonneg p]
    have w : 0 ≤ U/100+100*W := by positivity
    linarith only [mul_le_mul_of_nonneg_right a (mul_nonneg p x),mul_nonneg w x]
  · rw [abs_of_nonpos p]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left b p) x,
      mul_le_mul_of_nonneg_right l x,mul_nonpos_of_nonpos_of_nonneg p x]

end
end Voronoi.Lever
