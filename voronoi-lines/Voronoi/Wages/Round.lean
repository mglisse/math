import Voronoi.Wages.Length

/-!
# The price of an entire logarithm adds only linearly many bits
-/

namespace Voronoi.Wages

open Finset Towers Ledger Pace Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {a b k n m i j t h s r M A B N : ℕ}
open Repetition (bits)

theorem last_bits (b A : ℕ) : bits (Pace.last b A) ≤ bits A + 33*b+361 := by
  let B := 65 + Fast.price b A 3
  have x := price_bits b A 3
  have y : bits B ≤ 7 + bits (Fast.price b A 3) := by
    simpa only [show bits 65 = 7 by decide] using bit_add 65 (Fast.price b A 3)
  have f := expand_bits b B
  have g := expand_bits b (expand b B)
  have s := bit_mul (2^b) patterns
  rw [bit_pow_two,show bits patterns = 153 from bit_pow_two 152] at s
  apply (bit_mul (2^b*patterns) (expand b (expand b B))).trans
  omega

theorem fee_bits (b A : ℕ) : bits (Pace.fee b A) ≤ bits A + 105*b+811 := by
  apply (price_bits b (Pace.last b A) 9).trans
  have := last_bits b A
  omega

theorem initial_bits (b M : ℕ) (s : M ≤ 128) :
    bits (Pace.cost b 0 M) ≤ 17*b+51 := by
  apply (price_bits b ((M+1)^b) 1).trans
  have m : bits (M+1) ≤ 9 := (bit_mono (Nat.succ_le_succ s)).trans (by decide)
  have t := (bit_pow (M+1) b).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ m))
  omega

end
end Voronoi.Wages
