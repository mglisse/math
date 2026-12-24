import Voronoi.Pricing.Display

/-!
# Iterating depth without losing a level at each rounding
-/

namespace Voronoi.Staircase

open Finset Towers Ledger Recursive
open scoped Classical
noncomputable section

variable {a b c d k l h n m j i r s t : ℕ}

open Repetition (bits)

theorem raise (s k : ℕ) : tower s + k ≤ tower (s+k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (Towers.step _))

theorem time_room (a : h ≤ tower s + 2) : h ≤ tower (s+5) :=
  a.trans ((Nat.add_le_add_left (by decide : 2 ≤ 5) _).trans (raise s 5))

theorem depth_room (a : h ≤ tower s + 2) : 2^(shortHeight h) ≤ tower (s+5) := by
  have g : shortHeight h ≤ h + 1 + 1 := bit_small _
  have f : shortHeight h ≤ tower (s+4) := by have := raise s 4; omega
  rw [show s + 5 = (s+4)+1 by omega,rise]
  exact power_le f

theorem smaller (a : h ≤ tower (s+1) + 2) : shortHeight h ≤ tower s + 2 := by
  rw [rise] at a
  have p : 1 < 2 ^ tower s := Nat.one_lt_two_pow (Towers.pos s).ne'
  apply Ledger.enough _ (by omega)
  rw [pow_add]
  omega

theorem bounded (a : h ≤ tower 0 + 2) (b : ℕ) : bits (Short.price b h)+1 ≤ 5 := by
  have g : Short.price b h ≤ 2^h := Nat.find_min' _ (Timeline.short ..)
  have f := bit_mono g
  rw [bit_pow_two] at f
  rw [Towers.base] at a
  omega

theorem initial (h : ℕ) : bits (Short.price 0 h)+1 ≤ 5 := by
  have g : Short.price 0 h ≤ 2 := Nat.find_min' _ (Timeline.base _)
  exact (Nat.succ_le_succ (bit_mono g)).trans (by decide)

end
end Voronoi.Staircase
