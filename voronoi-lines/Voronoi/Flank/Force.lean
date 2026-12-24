import Voronoi.Flank.Lower

/-!
# Bounding the change of support on the far line
-/

namespace Voronoi.Flank

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ M V W A : ℝ}

theorem Sound.force (g : Sound r d α δ η) (p : 0 < d) (q : 0 < r)
    (_u : 0 ≤ δ) (v : 0 ≤ h) (k : r*α*h ≤ 10^90*d^2) :
    d^2/r + δ*h ≤ 10^95*d*η := by
  have t := mul_pos q (g.positive p q)
  have x : r*δ*h ≤ 10^94*d*r*η := by
    apply le_of_mul_le_mul_left _ p
    calc
      _ = (δ*d)*(r*h) := by ring
      _ ≤ (10^4*α*r*η)*(r*h) := mul_le_mul_of_nonneg_right g.turn (mul_nonneg q.le v)
      _ = 10^4*(r*α*h)*(r*η) := by ring
      _ ≤ 10^4*(10^90*d^2)*(r*η) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k (by norm_num)) t.le
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ q
  rw [add_mul,div_mul_cancel₀ _ q.ne']
  have a := mul_le_mul_of_nonneg_right g.value p.le
  have b := mul_pos t p
  rw [sq]
  linarith only [x,a,b]

theorem Sound.estimate (g : Sound r d α δ η) (p : 0 < d) (q : 0 < r)
    (u : 0 ≤ δ) (v : 0 ≤ h) (k : r*α*h ≤ 10^90*d^2)
    (w : 0 ≤ L) (y : L ≤ d) (o : W ≤ h) :
    L^2/r + δ*W ≤ 10^95*d*η :=
  (add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ w y 2) q.le)
    (mul_le_mul_of_nonneg_left o u)).trans (g.force p q u v k)

end
end Voronoi.Flank
