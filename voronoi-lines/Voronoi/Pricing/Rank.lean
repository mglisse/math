import Voronoi.Ledger.Colours
import Voronoi.CompactCuts.Uniform
import Voronoi.Recursive.Full
import Mathlib.Tactic.Linarith

/-!
# A scale that withstands all the logarithms in the rank calculation
-/

namespace Voronoi.Pricing

open Finset Towers Ledger Recursive
open scoped Classical
noncomputable section

variable {X : Type} {B W f g l d₁ b₁ j₁ h₁ r₁ k₁ : X → ℕ}
variable {a b c d k h n m j i r s t : ℕ}

open Repetition (bits)

def scale (k : ℕ) := (2*k+10)^2

theorem bit_scale (k : ℕ) : bits (scale k) ≤ (2*k+11)*2+1 := by
  have g := (bit_pow (2*k+10) 2).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (bit_small _)) 1)
  unfold scale
  exact g

theorem lower_step (h : n ≤ scale k * tower (r+1)) :
    lower k n ≤ scale k * tower r := by
  have g := (bit_mono h).trans (bit_mul _ _)
  rw [rise,bit_pow_two] at g
  have sz := bit_scale k
  have q : bits n ≤ (4*k+25) * tower r := by
    have := Towers.pos r
    nlinarith
  unfold lower
  apply (Nat.mul_le_mul_right k q).trans
  rw [mul_right_comm]
  apply Nat.mul_le_mul_right
  unfold scale
  nlinarith

theorem rank_bill (h : n ≤ scale k * tower r) :
    bill k r n ≤ scale k ^ k + r := by
  induction r generalizing n with
  | zero =>
    rw [Towers.base,mul_one] at h
    rw [bill,add_zero]
    exact Nat.pow_le_pow_left h _
  | succ r ih =>
    rw [bill]
    exact Nat.add_le_add_right (ih (lower_step h)) 1

end
end Voronoi.Pricing
