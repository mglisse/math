import Voronoi.Ranges.Majorant

/-!
# The ratio at one height dominates all smaller heights
-/

namespace Voronoi.Radix

open Finset Repetition
open scoped Classical
noncomputable section

variable {h j i a b x y k m n u v : ℕ}

open Agreement
open Exponent Exponent.Count Nearest Arbitrary

variable {r : ℕ} {f g : ℕ → ℕ}

/-- A common integer price for all smaller heights. -/
def unitCost (h : ℕ) := 2 * bits h / divisor h + 1

theorem unit_pos (h : ℕ) : 0 < unitCost h := Nat.succ_pos _

theorem unit_bound (h : ℕ) : unitCost h * divisor h ≤ 3 * bits h := by
  rw [unitCost,add_mul,one_mul]
  have := Nat.div_mul_le_self (2 * bits h) (divisor h)
  have := divisor_le h
  omega

theorem unit_ge (e : j ≤ h) : bits j ≤ unitCost h * divisor j := by
  apply Nat.le_of_mul_le_mul_right _ (divisor_pos h)
  have w : 2 * bits h ≤ unitCost h * divisor h := by
    rw [mul_comm (unitCost h)]
    exact (Nat.lt_mul_div_succ _ (divisor_pos _)).le
  rw [mul_right_comm (unitCost h)]
  exact (ratio e).trans (Nat.mul_le_mul_right _ w)

theorem majorant (a : Once.Cost r f) :
    ∃ g, Bound r g ∧ ∀ h j, j ≤ h → f j ≤ unitCost h * g h := by
  obtain ⟨u,t,p⟩ := a
  obtain ⟨k,q⟩ := t.power_bound
  refine ⟨_,((Bound.step r).add (.const 2)).pow k,?_⟩
  intro h j c
  apply Nat.le_of_mul_le_mul_right _ (divisor_pos j)
  exact (p j).trans ((Nat.mul_le_mul (unit_ge c)
    ((q j).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (Ranges.steps_mono r c) _) _))).trans_eq
       (mul_right_comm ..))

/-- The factor on the left already includes the denominator. -/
theorem round (h : ℕ) :
    unitCost (Budget.levels h) * divisor (Budget.levels h) ≤ 9 * steps 2 h := by
  exact (unit_bound _).trans ((Nat.mul_le_mul_left 3 (Ranges.height_bits _)).trans_eq (by ring))

end
end Voronoi.Radix
