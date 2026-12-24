import Voronoi.Towers.Binary

/-!
# Shifting the height by one or a few levels
-/

namespace Voronoi.Towers

open Finset
open scoped Classical
noncomputable section

variable {n m k j : ℕ}

theorem twice_le_pow (n : ℕ) : 2*n ≤ 2^n := by
  cases n with
  | zero => decide
  | succ n =>
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=n))

theorem twice_add_one (n : ℕ) : 2*n+1 ≤ 2^(n+1) :=
  (show 2*n+1 ≤ 2*(n+1) by omega).trans (twice_le_pow _)

theorem twice_le_tower (n : ℕ) : 2*n ≤ tower n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [rise]
    exact (twice_le_pow _).trans (power_le (dominated n))

theorem height_twice (n : ℕ) : 2 * logStar n ≤ n + 1 := by
  cases h : logStar n with
  | zero => omega
  | succ j =>
    have g := (twice_le_tower j).trans_lt (below (n:=n) (j:=j) (by omega))
    omega

theorem height_exp (n : ℕ) : logStar (2^n) ≤ logStar n + 1 :=
  height_le (by rw [rise]; exact power_le (ceil n))

theorem height_succ (n : ℕ) : logStar (n+1) ≤ logStar n + 1 :=
  (height_mono (Nat.lt_two_pow_self : n+1 ≤ 2^n)).trans (height_exp _)

theorem height_scale (n : ℕ) : logStar (2^(2*n+1)) ≤ logStar n + 3 := by
  have a := (height_mono (twice_add_one n)).trans (height_exp _)
  have b := height_succ n
  have c := height_exp (2*n+1)
  omega

end
end Voronoi.Towers
