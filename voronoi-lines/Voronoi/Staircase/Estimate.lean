import Voronoi.Staircase.Logarithm

/-!
# One constant for all interval counts and all list lengths
-/

namespace Voronoi.Staircase

open Finset Towers Ledger Recursive
open scoped Classical
noncomputable section

variable {a b c d k l h n m j i r s t : ℕ}

open Repetition (bits bits_large)

theorem double_exp (p : bits (bits a) ≤ n) : a ≤ 2^2^n :=
  (bits_large _).le.trans (power_le ((bits_large _).le.trans (power_le p)))

theorem price :
    ∃ K : ℕ, ∀ b h s, h ≤ tower s + 2 → Short.price b h ≤ 2^2^(K * weight b s) := by
  obtain ⟨K,h⟩ := log_cost
  exact ⟨K,fun b j s p => double_exp (h b j s p)⟩

theorem estimate :
    ∃ K : ℕ, ∀ b m, Timeline.Estimate b m (2^2^(K * weight b (logStar m)))
      (2^2^(K * weight b (logStar m))) := by
  obtain ⟨K,h⟩ := price
  refine ⟨K,fun b m => ?_⟩
  have g : bits m ≤ tower (logStar m) + 2 :=
    (bit_small m).trans ((Nat.succ_le_succ (Towers.ceil _)).trans (Nat.le_succ _))
  have p := h b (bits m) _ g
  exact (Short.valid b _).larger (bits_large _).le p p

end
end Voronoi.Staircase
