import Voronoi.Radix.Size

/-!
# The cost of one choice of origin and its uniform bound
-/

namespace Voronoi.Radix

open Finset Repetition
open scoped Classical
noncomputable section

variable {h j i a b x y k m n u v : ℕ}

theorem fee_bound (h : ℕ) : fee h * divisor h ≤ bits h * 32 := by
  have v : stride h ≤ base h := Nat.lt_two_pow_self.le
  have a : base h * divisor h ≤ 16 * bits h := by
    have := Nat.mul_le_mul_left (base h) ((digit_bound h).trans (Nat.mul_le_mul_left 2 v))
    rw [← mul_assoc, mul_comm _ 2, mul_assoc 2, ← pow_two] at this
    have := this.trans (Nat.mul_le_mul_left 2 (square h))
    omega
  have b : levels h * divisor h ≤ 7 * bits h := by
    have z := Nat.mul_le_mul_left (bits (h+2) / stride h) (digit_bound h)
    rw [← mul_assoc, mul_comm _ 2, mul_assoc 2] at z
    have := z.trans (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self ..))
    rw [levels,add_mul,one_mul]
    have := dividend h
    have := divisor_le h
    have : 1 ≤ bits h := Nat.succ_pos _
    omega
  rw [fee,add_mul,add_mul,one_mul,mul_assoc]
  have := divisor_le h
  omega

theorem fee_le (h : ℕ) : fee h ≤ bits h * 32 :=
  (Nat.le_mul_of_pos_right _ (divisor_pos h)).trans (fee_bound h)

theorem power_ratio (p : i ≤ j) : 2^i * (j+1) ≤ 2^j * (i+1) := by
  induction j, p using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [pow_succ',mul_assoc]
    have := Nat.mul_le_mul_left (2^i) (show j+1+1 ≤ 2*(j+1) by omega)
    rw [← mul_assoc,mul_comm _ 2,mul_assoc] at this
    exact this.trans (Nat.mul_le_mul_left 2 ih)

theorem bit_ratio (p : 0 < x) (e : x ≤ y) :
    x * bits y ≤ 2*y * bits x := by
  have h := bits_large x
  rw [bits,pow_succ'] at h
  refine (Nat.mul_le_mul_right _ h.le).trans ?_
  rw [mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left 2 ((power_ratio (Nat.log_mono_right e)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (p.trans_le e).ne')))

theorem ratio (e : j ≤ h) :
    bits j * divisor h ≤ 2 * bits h * divisor j :=
  bit_ratio (Nat.succ_pos _) (Nat.succ_le_succ (Nat.log_mono_right e))

end
end Voronoi.Radix
