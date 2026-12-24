import Voronoi.OrderedTriples.Example
import Voronoi.Towers.Compare

/-!
# One doubling costs at most one exponential after scaling
-/

namespace Voronoi.Density

open Schedules Towers OrderedTriples
open scoped Classical
noncomputable section

variable {d n m k j r : ℕ}

theorem scale_step (d x : ℕ) :
    2*d*(x*d^x) ≤ 2^(2*d*x) := by
  calc
    _ = (2 * (d*x)) * d^x := by rw [← mul_assoc,← mul_assoc]
    _ ≤ 2^(d*x) * (2^d)^x := Nat.mul_le_mul (twice_le_pow _)
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)
    _ = 2^(2*d*x) := by rw [←pow_mul,←pow_add,←two_mul,←mul_assoc]

theorem scaled_height (d j : ℕ) :
    logStar (2*d*growth d j) ≤ logStar (2*d*d) + j := by
  induction j with
  | zero => simp [growth]
  | succ j ih =>
    rw [growth]
    have a := (height_mono (scale_step d (growth d j))).trans (height_exp _)
    omega

theorem growth_pos (h : 0 < d) (j : ℕ) : 0 < growth d j := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [growth]
    exact Nat.mul_pos ih (Nat.pow_pos h)

end
end Voronoi.Density
