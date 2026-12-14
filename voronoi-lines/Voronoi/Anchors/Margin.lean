import Voronoi.Anchors.Bearing

/-!
# Fixed constants for a returning line
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n h D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B : ℝ} {a : Finset S.label → ℝ}

/-- The gap K is used both in angle and in diameter. -/
structure Margin (δ c ε η K : ℝ) : Prop where
  pd : 0 < δ
  cut : δ ≤ 1
  pc : 0 < c
  low : c ≤ 1
  tiny : ε ≤ η
  amount : 100*η = δ^2*c
  paid : η*c*K = 16

namespace Margin

variable (p : Margin δ c ε η K)
include p

theorem pos : 0 < η := by
  linarith only [p.amount,mul_pos (sq_pos_of_pos p.pd) p.pc]

theorem bound : 100*η ≤ δ*c := by
  rw [p.amount]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one p.pd.le p.cut (by decide)) p.pc.le

theorem size : η ≤ 1 := by
  linarith only [p.bound,mul_le_of_le_one_left p.pc.le p.cut,p.low]

theorem gain {x y : ℝ} (gap : K*x < y) : 16*x < η*c*y := by
  linarith only [mul_lt_mul_of_pos_left gap (mul_pos p.pos p.pc),congrArg (fun t => t*x) p.paid]

theorem small {x y : ℝ} (py : 0 < y) (gap : K*x < y) : 16*x < η*y :=
  (p.gain gap).trans_le (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p.pos.le p.low) py.le)

theorem penalty {s u w d : ℝ} (pd : 0 < d) (pw : c*d ≤ w)
    (far : δ*w ≤ u) (ps : 0 ≤ s) (near : s ≤ ε*d) :
    25*η*d*w ≤ (u^2-s^2)/2 ∧ s ≤ u := by
  have large := (mul_le_mul_of_nonneg_left pw p.pd.le).trans far
  have g : 100*η*d ≤ u := by
    linarith only [mul_le_mul_of_nonneg_right p.bound pd.le,large]
  have low : s ≤ η*d := near.trans (mul_le_mul_of_nonneg_right p.tiny pd.le)
  have h : s ≤ u/2 := by linarith only [g,low,mul_pos p.pos pd]
  have big := (mul_le_mul large far (mul_pos p.pd ((mul_pos p.pc pd).trans_le pw)).le
    ((mul_pos p.pd (mul_pos p.pc pd)).le.trans large))
  have eq := congrArg (fun t => t*d*w) p.amount
  constructor
  · linarith only [big,eq,pow_le_pow_left₀ ps h 2,sq_nonneg u]
  · linarith only [ps,h]

end Margin

end
end Voronoi.Anchors
