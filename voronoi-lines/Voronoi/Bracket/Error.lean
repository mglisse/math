import Voronoi.Bearing.Bound
import Voronoi.Watch.Whole

/-!
# One quadratic error estimate for both comparisons
-/

namespace Voronoi.Bracket

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Watch Bearing
variable {u v : Site R3} {Z N P X Y U : R3}
variable {s c P₀ r T J W H M δ α β ε ξ σ ρ : ℝ} {a : Sphere u} {b : Sphere v}

theorem small (p : 0 < r) (w : 0 ≤ W) (x : 0 ≤ σ) (y : σ ≤ 1)
    (l : 100*W ≤ r*α) (d : 100*|s| ≤ r*α)
    (m : α*W ≤ 4*|P₀|) (h : α*σ ≤ 8*J)
    (t : 2*r*(H+P₀) ≤ (W+|s| *σ)^2) :
    4*(H+P₀) ≤ |P₀|+|s| *J := by
  have j := mul_nonneg (abs_nonneg s) x
  have a : 16*(W+|s| *σ) ≤ r*α := by
    linarith only [w,l,d,mul_le_of_le_one_right (abs_nonneg s) y,abs_nonneg s]
  have b : α*(W+|s| *σ) ≤ 8*(|P₀|+|s| *J) := by
    linarith only [m,abs_nonneg P₀,mul_le_mul_of_nonneg_left h (abs_nonneg s)]
  apply le_of_mul_le_mul_left _ p
  linarith only [t,mul_le_mul_of_nonneg_right a (add_nonneg w j),
    mul_le_mul_of_nonneg_left b p.le]

end
end Voronoi.Bracket
