import Voronoi.Once.Bound

/-!
# A uniform coefficient for all subsamples

The tested triple estimate must hold at *every* smaller size with
a common coefficient. The price functions need not be monotone.
We take a majorant only here, after the last geometric step.
-/

namespace Voronoi.Ranges

open Exponent.Budget Repetition Agreement
noncomputable section

variable {r n m j h k d : ℕ} {f g : ℕ → ℕ}

theorem steps_mono (r : ℕ) (p : m ≤ n) : steps r m ≤ steps r n := by
  induction r with
  | zero => exact p
  | succ r ih =>
    rw [steps_succ,steps_succ]
    exact Nat.succ_le_succ (Nat.log_mono_right ih)

theorem majorant (a : Once.Cost r f) :
    ∃ g, Bound r g ∧ ∀ h j, j ≤ h → f j ≤ bits h * g h := by
  obtain ⟨u,t,p⟩ := a
  obtain ⟨k,q⟩ := t.power_bound
  refine ⟨_,((Bound.step r).add (.const 2)).pow k,?_⟩
  intro h j c
  exact ((Nat.le_mul_of_pos_right _ (Radix.divisor_pos j)).trans (p j)).trans (Nat.mul_le_mul (Nat.succ_le_succ (Nat.log_mono_right c))
    ((q j).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (steps_mono r c) _) _)))

theorem height : Bound 0 levels := by
  refine ((Bound.var.pow 4).add (.const 1)).mono ?_
  intro n
  exact Nat.succ_le_succ (Nat.log_le_self ..)

/-- The four labels of a mark contribute only a constant to the
length of the height. -/
theorem height_bits (n : ℕ) : bits (levels n) ≤ 3 * steps 2 n := by
  rcases eq_or_ne n 0 with rfl|p
  · decide
  have v : n^4 < 2^(bits n * 4) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (bits_large n) (by decide)
  have a : levels n ≤ bits n * 4 :=
    Nat.log_lt_of_lt_pow (pow_ne_zero _ p) v
  have b : levels n < 2^(bits (bits n)+2) := by
    rw [pow_add]
    exact a.trans_lt (Nat.mul_lt_mul_of_pos_right (bits_large _) (by decide))
  have c := Nat.log_lt_of_lt_pow (Nat.ne_of_gt (levels_pos n)) b
  have y : 1 ≤ bits (bits n) := Nat.succ_pos _
  change Nat.log 2 (levels n) + 1 ≤ 3 * bits (bits n)
  omega

theorem absorb (a : Bound (r+1) f) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → f (levels n) ≤ C * steps r n := by
  obtain ⟨C,v⟩ := Recursive.linear_bound (a.input height)
  refine ⟨2*C+1,by omega,?_⟩
  intro n p
  have h : 0 < steps r n := by
    cases r with
    | zero => exact p
    | succ r => rw [steps_succ]; exact Nat.succ_pos _
  exact (v n).trans ((Nat.mul_le_mul_left C (show steps r n + 1 ≤ 2*steps r n by omega)).trans
    ((le_of_eq (by ring : C*(2*steps r n) = 2*C*steps r n)).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _))))

end
end Voronoi.Ranges
