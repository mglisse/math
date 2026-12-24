import Voronoi.Wages.Limit

/-!
# The complete bit cost for a variable number of observations
-/

namespace Voronoi.Wages

open Finset Towers Ledger Pace Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {a b k n m i j t h s r M A B N : ℕ}
open Repetition (bits)

theorem cost_bits (b : ℕ) (s : M ≤ 128*tower r) :
    bits (Pace.cost b r M) ≤ (r+1)*(105*b+811) := by
  induction r generalizing M with
  | zero =>
    rw [base,mul_one] at s
    apply (initial_bits b M s).trans
    omega
  | succ r ih =>
    rw [Pace.cost,add_mul (r+1),one_mul]
    have x := ih (step_limit s)
    have y := fee_bits b (Pace.cost b r (Dash.limit M))
    omega

theorem cost_bound (b : ℕ) (s : M ≤ 128*tower r) :
    Pace.cost b r M ≤ 2^((r+1)*(105*b+811)) :=
  (Repetition.bits_large _).le.trans (power_le (cost_bits b s))

theorem at_power (b : ℕ) (s : h ≤ tower r) :
    bits (Pace.cost b (r+1) (2^h)) ≤ (r+2)*(105*b+811) :=
  cost_bits b (incoming s)

end
end Voronoi.Wages
