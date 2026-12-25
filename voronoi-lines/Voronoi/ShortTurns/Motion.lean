import Voronoi.ShortTurns.Pressure

/-!
# Support at the larger sphere bounds the turn from below
-/

namespace Voronoi.ShortTurns

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Travel
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}

/-- The selected pair may have arbitrarily small chord. A third
contact witnesses the diameter of the smaller sphere's contact set. -/
theorem motion (a : i ∈ S.M) (b : x ∈ i) (a' : j ∈ S.M) (b' : x ∈ j)
    (d : 1 ≤ S.d i) (far : 10000000000000000*S.r i ≤ S.r j)
    (box : ∀ y ∈ i, ‖S.Q i y‖ ≤ 402) (endpt : ‖S.Q j x‖ ≤ 402) :
    1 ≤ 1000*S.r i*‖normal S i x-normal S j x‖ := by
  by_contra! close
  obtain ⟨y,h⟩ := arm a x
  have t := Breadth.support a' b' i y
  have e : inner ℝ (normal S j x) (S.Q i y-S.Q j x) =
      inner ℝ (normal S j x) (S.Q i y-S.Q i x) := by
    rw [← sub_sub_sub_cancel_right (S.Q i y) (S.Q j x) (S.Q i x),inner_sub_right,
      real_inner_comm (S.Q j x-S.Q i x),orth_foot,sub_zero]
  rw [e] at t
  have c : ‖S.Q i y-S.Q j x‖ ≤ 804 :=
    (norm_sub_le _ _).trans (by linarith only [box _ h.mem,endpt])
  have p := pressure a b h d close.le
  have v := nonneg_of_mul_nonneg_right (zero_le_one.trans p)
    (mul_pos (by norm_num : (0:ℝ) < 10) (S.positive_r _ a))
  linarith only [t,p,pow_le_pow_left₀ (norm_nonneg _) c 2,mul_le_mul_of_nonneg_right far v]

end
end Voronoi.ShortTurns
