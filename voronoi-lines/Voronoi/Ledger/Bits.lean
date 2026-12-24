import Voronoi.Repetition.Bands
import Voronoi.Towers.Height

/-!
# Estimating the binary length of sums, products and powers
-/

namespace Voronoi.Ledger

open Finset Repetition
open scoped Classical
noncomputable section

variable {X : Type} {B W f g l : X → ℕ}
variable {a b c d k h n m j i r s t : ℕ}

theorem enough (h : a < 2^b) (p : 0 < b) : bits a ≤ b :=
  Nat.log_lt_of_lt_pow' p.ne' h

theorem bit_mono (h : a ≤ b) : bits a ≤ bits b :=
  Nat.succ_le_succ (Nat.log_mono_right h)

theorem bit_small (a : ℕ) : bits a ≤ a+1 :=
  Nat.succ_le_succ (Nat.log_le_self _ _)

theorem bit_pow_two (a : ℕ) : bits (2^a) = a+1 := by
  rw [bits,Nat.log_pow (by decide : 1 < 2)]

theorem bit_mul (a b : ℕ) : bits (a*b) ≤ bits a + bits b := by
  apply enough _ (Nat.add_pos_left (bits_pos a) _)
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (bits_large a) (bits_large b)

theorem bit_add (a b : ℕ) : bits (a+b) ≤ bits a + bits b := by
  have p := bits_pos a
  have q := bits_pos b
  apply enough _ (by omega)
  rcases le_total a b with l|l
  · have s := Towers.power_le (show bits b + 1 ≤ bits a + bits b by omega)
    rw [pow_succ] at s
    have := bits_large b
    omega
  · have s := Towers.power_le (show bits a + 1 ≤ bits a + bits b by omega)
    rw [pow_succ] at s
    have := bits_large a
    omega

theorem bit_pow (a b : ℕ) : bits (a^b) ≤ bits a*b+1 := by
  refine (bit_mono (Nat.pow_le_pow_left (bits_large a).le b)).trans ?_
  rw [←pow_mul,bit_pow_two]

end
end Voronoi.Ledger
