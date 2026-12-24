import Voronoi.Flank.Square

/-!
# Converting the obstacle estimate into a bound on a short chord
-/

namespace Voronoi.Flank

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ M V W A : ℝ}

theorem finish (p : 0 < d) (q : 0 < L) (u : 0 < G)
    (c : 10^120*L ≤ d) (s : M ≤ 10^80*G)
    (l : d*G ≤ 10^6*L*V) (h : V ≤ 10^97*d+10*M) :
    G ≤ 10^105*L := by
  apply le_of_mul_le_mul_left _ p
  linarith only [mul_le_mul_of_nonneg_right c u.le,mul_le_mul_of_nonneg_left h q.le,
    mul_le_mul_of_nonneg_left s q.le,mul_pos q u,mul_pos p q,l]

theorem far (g : Sound r d α δ η) (p : 0 < d) (q : 0 < r)
    (u : 0 < D) (v : 0 ≤ σ) (k : σ*α ≤ 40*D) (x : G ≤ 2*(D+δ*σ))
    (y : 0 < R) (z : 0 < G) (c : 10^120*(r*D) ≤ d) (t : M ≤ 10^80*(R*G))
    (s : R*η ≤ 10^97*d+10*M) :
    R*G ≤ 10^105*(r*D) :=
  finish p (mul_pos q u) (mul_pos y z) c t (g.pressure p q u v k x y) s

end
end Voronoi.Flank
