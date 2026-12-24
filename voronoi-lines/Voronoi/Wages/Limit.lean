import Voronoi.Wages.Round

/-!
# Each step decreases the required tower height
-/

namespace Voronoi.Wages

open Finset Towers Ledger Pace Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {a b k n m i j t h s r M A B N : ℕ}
open Repetition (bits)

theorem step_limit (s : M ≤ 128*tower (r+1)) : Dash.limit M ≤ 128*tower r := by
  have x := bit_mono s
  rw [rise] at x
  have y := bit_mul 128 (2^tower r)
  rw [bit_pow_two,show bits 128 = 8 by decide] at y
  have z : Nat.log 2 M ≤ bits M := Nat.le_succ _
  have p := pos r
  rw [Dash.limit_formula]
  omega

theorem incoming (s : h ≤ tower r) : 2^h ≤ 128*tower (r+1) :=
  (power_le s).trans (by rw [rise]; exact Nat.le_mul_of_pos_left _ (by decide))

theorem enough (s : logStar h ≤ r) : h ≤ tower r :=
  (Towers.ceil _).trans (strict.monotone s)

end
end Voronoi.Wages
