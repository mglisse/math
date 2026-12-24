import Voronoi.Ranges.Majorant
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# From integer binary lengths to iterated real logarithms
-/

namespace Voronoi

/-- Start with at least two, then apply one plus the binary logarithm
a fixed number of times. -/
noncomputable def lineLog (r n : ℕ) : ℝ :=
  (fun x : ℝ => 1 + Real.logb 2 x)^[r] (max 2 (n : ℝ))

end Voronoi

namespace Voronoi.Ranges

open Exponent.Budget Repetition Agreement
noncomputable section

variable {r n m j h k d : ℕ} {f g : ℕ → ℕ}

theorem real_step (r n : ℕ) : lineLog (r+1) n = 1 + Real.logb 2 (lineLog r n) :=
  Function.iterate_succ_apply' _ _ _

theorem real_min (r n : ℕ) : 2 ≤ lineLog r n := by
  induction r with
  | zero => exact le_max_left ..
  | succ r ih =>
    rw [real_step]
    have w := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) ih
    rw [Real.logb_self_eq_one (by norm_num)] at w
    linarith only [w]

theorem real_bound (r : ℕ) (pn : 1 ≤ n) : (steps r n : ℝ) ≤ lineLog r n := by
  induction r with
  | zero => exact le_max_right ..
  | succ r ih =>
    have w : 1 ≤ steps r n := by
      cases r with
      | zero => exact pn
      | succ r => rw [steps_succ]; exact Nat.succ_pos _
    have a : (1 : ℝ) ≤ steps r n := by exact_mod_cast w
    have d := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (zero_lt_one.trans_le a) ih
    have c := Nat.floor_le (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) a)
    have t : (Nat.log 2 (steps r n) : ℝ) ≤ Real.logb 2 (steps r n) := by
      rw [← Real.natFloor_logb_natCast]
      norm_num only [Nat.cast_ofNat]
      exact c
    rw [steps_succ,bits,Nat.cast_add,Nat.cast_one,real_step,add_comm]
    exact add_le_add_right (t.trans d) _

end
end Voronoi.Ranges
