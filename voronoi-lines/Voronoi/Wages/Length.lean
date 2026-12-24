import Voronoi.Wages.Rates

/-!
# Binary length of the cost of a round of reference selection
-/

namespace Voronoi.Wages

open Finset Towers Ledger Pace Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {a b k n m i j t h s r M A B N : ℕ}
open Repetition (bits)

open Log.Tournament

theorem shrink_bits (b : ℕ) : bits (shrink b) ≤ b+6 := by
  have t := bit_mul 16 (2^b)
  rw [bit_pow_two,show bits 16 = 5 by decide] at t
  unfold shrink
  omega

theorem expand_bits (b A : ℕ) : bits (expand b A) ≤ bits A + 4*b + 25 := by
  have t := bit_add (16*shrink b) (shrink b ^ 2 * (2^b * A))
  have x := bit_mul 16 (shrink b)
  rw [show bits 16 = 5 by decide] at x
  have y := bit_mul (shrink b ^ 2) (2^b * A)
  have z := bit_pow (shrink b) 2
  have w := bit_mul (2^b) A
  rw [bit_pow_two] at w
  have s := shrink_bits b
  unfold expand
  omega

theorem price_bits (b A n : ℕ) :
    bits (Fast.price b A n) ≤ bits A + n*(8*b+50) := by
  induction n with
  | zero => rw [Fast.price,zero_mul,add_zero]
  | succ n ih =>
    rw [Fast.price,add_mul,one_mul]
    have x := expand_bits b (Fast.price b A n)
    have y := expand_bits b (expand b (Fast.price b A n))
    omega

end
end Voronoi.Wages
