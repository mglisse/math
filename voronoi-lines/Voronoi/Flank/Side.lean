import Voronoi.Pitch.Travel

/-!
# Choosing a side on which a second sphere sees the far direction
-/

namespace Voronoi.Flank

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ M V W A : ℝ}

/-- The two inequalities pay for the old support value and its change. -/
structure Sound (r d α δ η : ℝ) : Prop where
  value : d ≤ 10^4*r*η
  turn : δ*d ≤ 10^4*α*r*η

theorem before (p : 0 < d) (q : 0 < α) (h : d ≤ 4*A)
    (t : A ≤ r*η+δ*W) (w : 0 ≤ W) (l : 100*α*W ≤ d)
    (y : δ ≤ 2*α) : Sound r d α δ η := by
  have v : d ≤ 10*r*η := by
    linarith only [p,h,t,l,mul_le_mul_of_nonneg_right y w]
  constructor
  · linarith only [v,p]
  linarith only [mul_le_mul_of_nonneg_right y p.le,
    mul_le_mul_of_nonneg_left v q.le,mul_pos q p]

theorem after (p : 0 < d) (q : 0 < α) (h : A ≤ d)
    (t : δ*W ≤ 10*(A+r*η)) (w : 0 ≤ W) (l : d < 100*α*W)
    (y : 10^8*α ≤ δ) : Sound r d α δ η := by
  have v : d ≤ r*η := by
    linarith only [t,h,l,mul_le_mul_of_nonneg_right y w,p]
  have z : 0 < δ := lt_of_lt_of_le (mul_pos (by norm_num) q) y
  have m : δ*W ≤ 20*(r*η) := by linarith only [v,t,h]
  constructor
  · linarith only [v,p]
  linarith only [mul_le_mul_of_nonneg_left l.le z.le,
    mul_le_mul_of_nonneg_left m q.le,mul_pos q (p.trans_le v)]

end
end Voronoi.Flank
