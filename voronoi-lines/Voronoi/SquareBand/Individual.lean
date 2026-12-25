import Voronoi.SquareBand.Weights

/-!
# Counting against the total number of pair ranges
-/

namespace Voronoi.SquareBand

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder Breadth Paths Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3} {χ : Option ℕ}
variable {P : Angles (some d)} {R₀ : Paths.Rule}
variable {α : Type} [LinearOrder α] {F : Finset (Finset α)}
variable {r : Finset α → ℕ} {u : α × α → Finset ℝ} {a : ℝ}

theorem weighted :
    ∃ C : ℕ, ∀ n : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α],
      1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ (A : α → Site R3), Skew A → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ d h : Finset α → ℝ, ∀ M : Finset (Finset α), (∀ i ∈ M, Paths.Eligible A d h k i) →
      ∀ u, Covered M (fun i => d i/h i) u →
        M.card ≤ (∑ e ∈ support M, (u e).card) * 2^((logStar n+2)^C) := by
  obtain ⟨C,c⟩ := square
  refine ⟨C+2,?_⟩
  intro n α _ _ s l L sk k pk cap d h M v u p
  refine le_trans (p.pay (n:=2^((logStar n+2)^C)) ?_) (Nat.mul_le_mul_left _ (enlarge C n))
  intro j
  have pos : 0 ≤ Precision.lower j := by
    cases j with
    | zero => exact zero_le_one
    | succ k => exact zero_le_one.trans (Precision.one_le_ceiling k)
  apply c n s l L sk k pk cap d h _ (fun _ m => v _ (mem_filter.mp m).1)
  refine ⟨_,pos,?_⟩
  intro i m
  obtain ⟨mi,e⟩ := mem_filter.mp m
  obtain ⟨w,_,_,t,_⟩ := v _ mi
  have b : 0 ≤ d i := t.symm ▸ Metric.diam_nonneg
  have a := fits (p.one mi (by omega))
  change band (d i/h i) = j at e
  rw [← e,show d i^2/h i = (d i/h i)*d i by ring]
  exact ⟨mul_le_mul_of_nonneg_right a.1 b,mul_le_mul_of_nonneg_right a.2 b⟩

end
end Voronoi.SquareBand
