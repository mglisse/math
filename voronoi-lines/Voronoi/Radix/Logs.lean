import Voronoi.Radix.Integer

/-!
# A lower estimate on the denominator
-/

namespace Voronoi.Radix

open Finset Repetition
open scoped Classical
noncomputable section

variable {h j i a b x y k m n u v : ℕ}

open Agreement
open Exponent Exponent.Count Nearest Arbitrary

variable {r : ℕ} {f g : ℕ → ℕ}

theorem real_upper (r : ℕ) (hn : 1 ≤ n) : lineLog r n ≤ 4 * (steps r n : ℝ) := by
  induction r with
  | zero =>
    change max 2 (n : ℝ) ≤ 4 * n
    have e : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact max_le (by linarith) (by linarith)
  | succ r ih =>
    have u : 4 * steps r n ≤ 2 ^ (bits (steps r n) + 2) := by
      rw [pow_add]
      have := bits_large (steps r n)
      omega
    have t : lineLog r n ≤ 2 ^ (bits (steps r n) + 2) :=
      ih.trans (by exact_mod_cast u)
    have p : 0 < lineLog r n := lt_of_lt_of_le (by norm_num) (Ranges.real_min r n)
    have b := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) p t
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),Nat.cast_add,Nat.cast_ofNat] at b
    rw [steps_succ,Ranges.real_step]
    have w : (1:ℝ) ≤ bits (steps r n) := by
      exact_mod_cast (show 1 ≤ bits (steps r n) from Nat.succ_pos _)
    linarith only [w,b]

theorem third (hn : 1 ≤ n) : lineLog 3 n ≤ 4 * (divisor (Budget.levels n) : ℝ) := by
  have b : steps 1 n ≤ Budget.levels n :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.le_self_pow (by decide : 4 ≠ 0) n))
  have a : steps 3 n ≤ divisor (Budget.levels n) :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.succ_le_succ (Nat.log_mono_right b)))
  exact (real_upper 3 hn).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) (by norm_num))

end
end Voronoi.Radix
