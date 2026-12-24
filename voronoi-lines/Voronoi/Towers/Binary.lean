import Mathlib.Data.Nat.Hyperoperation
import Mathlib.Data.Nat.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The tower of twos and its inverse
-/

namespace Voronoi.Towers

open Finset
open scoped Classical
noncomputable section

variable {n m k j : ℕ}

def tower (n : ℕ) := hyperoperation 4 2 n

theorem base : tower 0 = 1 := hyperoperation_ge_three_eq_one 1 2

theorem rise (n : ℕ) : tower (n+1) = 2 ^ tower n :=
  (hyperoperation_recursion 3 2 n).trans (hyperoperation_three _ _)

theorem step (n : ℕ) : tower n < tower (n+1) := by
  rw [rise]
  exact Nat.lt_two_pow_self

theorem strict : StrictMono tower := strictMono_nat_of_lt_succ step

theorem dominated (n : ℕ) : n < tower n := by
  induction n with
  | zero => rw [base]; decide
  | succ n ih => exact lt_of_le_of_lt ih (step n)

theorem pos (n : ℕ) : 0 < tower n := lt_of_le_of_lt (Nat.zero_le _) (dominated n)

theorem power_le (h : n ≤ m) : 2^n ≤ (2:ℕ)^m :=
  Nat.pow_le_pow_right (by decide) h

/-- Number of binary logarithms needed to reach at most one. -/
def logStar (n : ℕ) := sInf {j : ℕ | n ≤ tower j}

theorem ceil (n : ℕ) : n ≤ tower (logStar n) :=
  Nat.sInf_mem (s:={j : ℕ | n ≤ tower j}) ⟨n,(dominated n).le⟩

theorem height_le (h : n ≤ tower m) : logStar n ≤ m :=
  Nat.sInf_le (s:={j : ℕ | n ≤ tower j}) h

theorem height_mono : Monotone logStar :=
  fun _ _ h => height_le (h.trans (ceil _))

theorem below (h : j < logStar n) : tower j < n :=
  lt_of_not_ge fun b => h.not_ge (height_le b)

theorem exact_height (j : ℕ) : logStar (tower j) = j :=
  (height_le le_rfl).antisymm (strict.le_iff_le.mp (ceil _))

theorem height_tendsto : Filter.Tendsto logStar Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.2 fun k => ?_
  exact Filter.eventually_atTop.2 ⟨tower k,fun _ e => (exact_height k).symm.le.trans
    (height_mono e)⟩

end
end Voronoi.Towers
