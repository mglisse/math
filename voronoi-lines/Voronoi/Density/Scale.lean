import Voronoi.Density.Round

/-!
# Choosing the number of rounds from the total budget
-/

namespace Voronoi.Density

open Schedules Towers OrderedTriples
open scoped Classical
noncomputable section

variable {d n m k j r : ℕ}

def rounds (n : ℕ) := logStar n - logStar (logStar n) - 4

def block (r : ℕ) := growth (2^r) r

theorem block_pos (r : ℕ) : 0 < block r := growth_pos (Nat.pow_pos (by decide)) _

theorem block_height (h : 0 < r) : logStar (3 * block r) ≤ logStar r + 3 + r := by
  have a : 2 ≤ 2^r := (Nat.pow_one 2).symm.le.trans (power_le h)
  have b : 3 ≤ 2 * 2^r := by omega
  have e : 2 * 2^r * 2^r = (2:ℕ)^(2*r+1) := by
    rw [mul_assoc,←pow_add,Nat.pow_succ',two_mul r]
  have g := scaled_height (2^r) r
  rw [e] at g
  exact ((height_mono (Nat.mul_le_mul_right (block r) b)).trans g).trans
    (Nat.add_le_add_right (height_scale _) _)

theorem fits (h : 3 ≤ n) : 3 * block (rounds n) ≤ n := by
  by_cases a : rounds n = 0
  · simpa only [a,block,growth,pow_zero,mul_one] using h
  have p := Nat.pos_of_ne_zero a
  have b := block_height p
  have g : rounds n ≤ logStar n := by unfold rounds; omega
  have q := height_mono g
  have f : logStar (3 * block (rounds n)) < logStar n := by
    have e : rounds n = logStar n - logStar (logStar n) - 4 := rfl
    omega
  exact ((Towers.ceil _).trans_lt (below f)).le

end
end Voronoi.Density
