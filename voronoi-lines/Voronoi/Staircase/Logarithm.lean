import Voronoi.Staircase.Iterate

/-!
# A bound on two binary logarithms of the repetition price
-/

namespace Voronoi.Staircase

open Finset Towers Ledger Recursive
open scoped Classical
noncomputable section

variable {a b c d k l h n m j i r s t : ℕ}

open Repetition (bits)

def weight (b s : ℕ) := (bits b + s + 1)*(s+1)

theorem weight_pos (b s : ℕ) : 0 < weight b s :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem regroup (b d k s : ℕ) :
    (d + bits b + 2*s + 10)*(k*s) + 4 ≤ ((d+12)*k+4) * weight b s := by
  have a : d + bits b + 2*s + 10 ≤ (d+12)*(bits b+s+1) := by
    rw [mul_add,mul_one,add_mul d]
    have := Nat.zero_le (d*(bits b+s))
    omega
  have p := Nat.mul_le_mul a (Nat.mul_le_mul_left k (Nat.le_succ s))
  rw [add_mul ((d+12)*k)]
  refine Nat.add_le_add (p.trans_eq ?_) (Nat.le_mul_of_pos_right _ (weight_pos ..))
  unfold weight
  rw [Nat.succ_eq_add_one]
  ring

theorem log_cost :
    ∃ K : ℕ, ∀ b h s, h ≤ tower s + 2 →
      bits (bits (Short.price b h)) ≤ K * weight b s := by
  obtain ⟨d,k,u⟩ := all_steps
  refine ⟨(d+12)*k+4,fun b h s t => ?_⟩
  have p := bit_mono ((Nat.le_succ _).trans (u b h s t))
  exact p.trans ((bit_total ..).trans (regroup ..))

end
end Voronoi.Staircase
