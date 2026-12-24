import Voronoi.Flank.Force

/-!
# The quadratic obstacle inequality bounds the far reading
-/

namespace Voronoi.Flank

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ M V W A : ℝ}

theorem amount (p : 0 < d) (q : 0 < R) (u : 0 < η) (v : 0 ≤ M)
    (w : 0 ≤ W) (l : W ≤ d+M) (k : A ≤ 10^95*d*η)
    (s : (R*η)^2 ≤ W^2+2*R*A+2*M*(R*η)) :
    R*η ≤ 10^97*d+10*M := by
  by_contra! h
  have t := mul_pos q u
  have x : W ≤ R*η/5 := by linarith only [p,v,l,h]
  have z := pow_le_pow_left₀ w x 2
  have a := mul_le_mul_of_nonneg_left k q.le
  have g := mul_lt_mul_of_pos_right h t
  have b := mul_pos p t
  have c := mul_nonneg v t.le
  linarith only [s,z,g,a,b,c,sq_nonneg (R*η)]

end
end Voronoi.Flank
