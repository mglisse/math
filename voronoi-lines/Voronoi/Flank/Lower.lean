import Voronoi.Flank.Side

/-!
# Two lower bounds on the effect of the far line
-/

namespace Voronoi.Flank

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ M V W A : ℝ}

theorem Sound.positive (g : Sound r d α δ η) (p : 0 < d) (q : 0 < r) : 0 < η :=
  pos_of_mul_pos_right (p.trans_le g.value) (mul_pos (by norm_num) q).le

theorem Sound.compare (g : Sound r d α δ η) (p : 0 < d) (q : 0 < r)
    (u : 0 < D) (v : 0 ≤ σ) (k : σ*α ≤ 40*D) (x : G ≤ 2*(D+δ*σ)) :
    d*G ≤ 10^6*(r*D)*η := by
  have t := mul_pos q (g.positive p q)
  linarith only [mul_le_mul_of_nonneg_right g.value u.le,
    mul_le_mul_of_nonneg_right g.turn v,mul_le_mul_of_nonneg_right k t.le,
    mul_le_mul_of_nonneg_left x p.le,mul_pos t u]

theorem Sound.pressure (g : Sound r d α δ η) (p : 0 < d) (q : 0 < r)
    (u : 0 < D) (v : 0 ≤ σ) (k : σ*α ≤ 40*D) (x : G ≤ 2*(D+δ*σ))
    (y : 0 < R) : d*(R*G) ≤ 10^6*(r*D)*(R*η) := by
  linarith only [mul_le_mul_of_nonneg_right (g.compare p q u v k x) y.le]

end
end Voronoi.Flank
