import Voronoi.Staircase.Multiply

/-!
# Iteration to a bounded list
-/

namespace Voronoi.Staircase

open Finset Towers Ledger Recursive
open scoped Classical
noncomputable section

variable {a b c d k l h n m j i r s t : ℕ}

open Repetition (bits)

theorem all_steps :
    ∃ d k : ℕ, ∀ b h s, h ≤ tower s + 2 → bits (Short.price b h)+1 ≤ total d k b s := by
  obtain ⟨d,k,u⟩ := Pricing.descent
  refine ⟨d,k,?_⟩
  intro b h s
  induction s generalizing b h with
  | zero => exact fun g => (bounded g b).trans (floor ..)
  | succ s ih =>
    intro g
    by_cases q : b = 0
    · subst b; exact (initial h).trans (floor ..)
    have a := u b (s+1+5) h (Nat.pos_of_ne_zero q) (time_room g) (depth_room g)
    exact a.trans ((Nat.mul_le_mul_left _ (ih _ _ (smaller g))).trans (multiply ..))

theorem bit_total (b d k s : ℕ) :
    bits (total d k b s) ≤ (d + bits b + 2*s + 10)*(k*s) + 4 := by
  have a : bits (amount d b s) ≤ d + bits b + 2*s + 10 := by
    unfold amount
    refine (bit_add ..).trans ?_
    have u := bit_add (d+b+s) (2^(s+5))
    rw [bit_pow_two] at u
    have := bit_add (d+b) s
    have := bit_add d b
    have := bit_small d
    have := bit_small s
    have : bits 3 = 2 := by decide
    omega
  have p := (bit_mul (amount d b s ^ (k*s)) 5).trans
    (Nat.add_le_add_right ((bit_pow ..).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ a) 1)) _)
  rw [show bits 5 = 3 by decide] at p
  exact p

end
end Voronoi.Staircase
