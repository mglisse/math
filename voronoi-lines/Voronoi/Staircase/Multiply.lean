import Voronoi.Staircase.Heights

/-!
# A common factor for all the descents
-/

namespace Voronoi.Staircase

open Finset Towers Ledger Recursive
open scoped Classical
noncomputable section

variable {a b c d k l h n m j i r s t : ℕ}

def amount (d b s : ℕ) := d+b+s+2^(s+5)+3

def total (d k b s : ℕ) := amount d b s ^ (k*s) * 5

theorem floor (d k b s : ℕ) : 5 ≤ total d k b s :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (show 0 < amount d b s from Nat.succ_pos _))

theorem multiply (d k b s : ℕ) :
    (d + b + 2^(s+1+5)+3)^k * total d k (b+1) s ≤ total d k b (s+1) := by
  have p : d + b + 2^(s+1+5)+3 ≤ amount d b (s+1) := by unfold amount; omega
  have q : amount d (b+1) s ≤ amount d b (s+1) := by
    have := power_le (show s+5 ≤ s+1+5 by omega)
    unfold amount
    omega
  rw [total,total,←mul_assoc,Nat.mul_succ k s,add_comm (k*s),pow_add (amount d b (s+1))]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left p _)
    (Nat.pow_le_pow_left q _))

end
end Voronoi.Staircase
