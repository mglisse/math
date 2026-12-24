import Voronoi.Light.Tree

/-!
# Choosing a branching factor on the light depths
-/

namespace Voronoi.Radix

open Finset Repetition
open scoped Classical
noncomputable section

variable {h j i a b x y k m n u v : ℕ}

/-- The factor gained in the denominator of the bound. Here h
is a binary height, of order log n. -/
def divisor (h : ℕ) := bits (bits h)

/-- The number of bits in one digit. -/
def stride (h : ℕ) := divisor h / 2 + 1

def base (h : ℕ) := 2 ^ stride h

def levels (h : ℕ) := bits (h+2) / stride h + 1

def fee (h : ℕ) := base h + 1 + 2 * levels h

theorem stride_pos (h : ℕ) : 0 < stride h := Nat.succ_pos _

theorem divisor_pos (h : ℕ) : 0 < divisor h := Nat.succ_pos _

theorem base_pos (h : ℕ) : 0 < base h := pow_pos (by decide : 0 < (2:ℕ)) _

theorem reach (h : ℕ) : h + 2 < base h ^ levels h := by
  rw [base,← pow_mul]
  exact (bits_large _).trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.lt_mul_div_succ _ (stride_pos h)).le)

theorem dividend (h : ℕ) : bits (h+2) ≤ bits h + 2 := by
  have y : h + 2 < 2^(bits h + 2) := by
    have := bits_large h
    rw [pow_add]
    omega
  exact Nat.log_lt_of_lt_pow (by omega) y

theorem length_le {a : ℕ} (p : 0 < a) : bits a ≤ a := by
  exact Nat.log_lt_of_lt_pow p.ne' Nat.lt_two_pow_self

theorem divisor_le (h : ℕ) : divisor h ≤ bits h :=
  length_le (Nat.succ_pos _)

theorem digit_bound (h : ℕ) : divisor h ≤ 2 * stride h := by unfold stride; omega

theorem square (h : ℕ) : base h ^ 2 ≤ 8 * bits h := by
  have t : 2^divisor h ≤ 2 * bits h := by
    rw [divisor,bits,pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
    exact Nat.pow_log_le_self _ (Nat.succ_ne_zero _)
  have w : stride h * 2 ≤ divisor h + 2 := by unfold stride; omega
  rw [base,← pow_mul]
  refine (Nat.pow_le_pow_right (by decide) w).trans ?_
  rw [pow_add]
  omega

end
end Voronoi.Radix
