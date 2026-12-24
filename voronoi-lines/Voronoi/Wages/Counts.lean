import Voronoi.Pace.Fixed
import Voronoi.Ledger.Sums

/-!
# Exact costs in test size and observation count
-/

namespace Voronoi.Wages

open Finset Towers Ledger Pace Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {a b k n m i j t h s r M A B N : ℕ}
open Repetition (bits)

theorem tests (N n : ℕ) : Fast.tests N n = 3^n*N := by
  induction n with
  | zero => rw [Fast.tests,pow_zero,one_mul]
  | succ n ih => rw [Fast.tests,ih,Nat.pow_succ',mul_assoc]

theorem budget (k n : ℕ) : Fast.budget k n = (36*36)^n*k := by
  induction n with
  | zero => rw [Fast.budget,pow_zero,one_mul]
  | succ n ih => rw [Fast.budget,ih,Nat.pow_succ',mul_assoc (36*36) ((36*36)^n) k]

theorem test_ratio (N : ℕ) : larger N = (6*3^12)*N := by
  rw [larger,tests,tests]
  ring

def ratio : ℕ := patterns*(36*36)^13

theorem with_patterns (x B : ℕ) :
    (36*36)^9*(x*(36*36*((36*36)^3*B))) = x*(36*36)^13*B := by ring

theorem budget_step (x B : ℕ) :
    Fast.budget (x * (36*36 * Fast.budget B 3)) 9 = (x*(36*36)^13)*B := by
  rw [budget,budget]
  exact with_patterns x B

theorem layer_ratio (B : ℕ) : need B = ratio*B :=
  budget_step patterns B

end
end Voronoi.Wages
