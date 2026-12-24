import Voronoi.Rates.Steps

/-!
# Padding the input by the length of the list
-/

namespace Voronoi.Rates

open Finset Tier Towers Ledger
open scoped Classical
noncomputable section

variable {μ : Basis}
variable {a b d k n m i j r h : ℕ} {f g x y z : ℕ → ℕ}
open Agreement (steps)
open Current (rounds)

theorem padded (h a : ℕ) :
    steps (rounds h) (2^(Synchrony.height a h)) ≤ 2*(a+turns h)+4+(1+turns h) := by
  change steps (turns h) (Repetition.bits (2^(2*a+2*h))) ≤ _
  rw [bit_pow_two]
  exact (steps_add ..).trans (Nat.add_le_add
    ((steps_add ..).trans (Nat.add_le_add
      ((twice ..).trans (Nat.mul_le_mul_left 2 (steps_pad ..)))
      ((twice ..).trans (Nat.mul_le_mul_left 2 (shrink h)))))
    (steps_pad ..))

theorem turns_cost (μ : Basis) : Rate μ 0 turns := (Tier.height μ).add (.const 1)

theorem time (p : Rate μ d f) :
    Rate μ d (fun h => steps (rounds h) (2^(Synchrony.height (f h) h))) := by
  have t := (turns_cost μ).lift (Nat.zero_le d)
  exact ((((Rate.const 2).mul (p.add t)).add (.const 4)).add
    ((Rate.const 1).add t)).mono fun _ => padded ..

end
end Voronoi.Rates
