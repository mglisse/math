import Voronoi.Towers.Height
import Voronoi.Lower.Inverse

/-!
# Comparison with the inverse in the geometric lower bound
-/

namespace Voronoi.Towers

open Finset
open scoped Classical
noncomputable section

variable {n m k j : ℕ}

theorem pow_le_three (n : ℕ) : 2^n ≤ ack 3 n := by
  rw [ack_three,pow_add]
  have h : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)
  norm_num
  omega

theorem tower_le_four (n : ℕ) : tower n ≤ ack 4 n := by
  induction n with
  | zero => rw [base]; exact ack_pos _ _
  | succ n ih =>
    rw [rise,show ack 4 (n+1) = ack 3 (ack 4 n) from ack_succ_succ _ _]
    exact (power_le ih).trans (pow_le_three _)

theorem inverse_le_height (n : ℕ) :
    Lower.inverseAckermann n ≤ max 4 (logStar n) :=
  Lower.inverse_le (((ceil n).trans (tower_le_four _)).trans
    (ack_le_ack (le_max_left _ _) (le_max_right _ _)))

end
end Voronoi.Towers
