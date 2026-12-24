import Voronoi.Current.Rounds

/-!
# Extra entries in a synchronized list
-/

namespace Voronoi.Rates

open Finset Tier Towers Ledger
open scoped Classical
noncomputable section

variable {a b d k n m i j r h : ℕ} {f g x y z : ℕ → ℕ}
open Agreement (steps)
open Current (rounds)

theorem steps_pad (r a : ℕ) : steps r a ≤ a+r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Agreement.steps_succ]
    exact (bit_small _).trans (Nat.succ_le_succ ih)

theorem steps_add (r a b : ℕ) : steps r (a+b) ≤ steps r a + steps r b := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Agreement.steps_succ,Agreement.steps_succ,Agreement.steps_succ]
    exact (bit_mono ih).trans (bit_add ..)

theorem twice (r a : ℕ) : steps r (2*a) ≤ 2*steps r a := by
  rw [two_mul,two_mul]
  exact steps_add ..

def turns (h : ℕ) := logStar h + 1

theorem shrink (h : ℕ) : steps (turns h) h ≤ 2 :=
  CompactCuts.short (((Towers.ceil _).trans (step _).le).trans (Nat.le_succ _))

end
end Voronoi.Rates
