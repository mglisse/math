import Voronoi.SquareBand.Individual

/-!
# An independently chosen square range on each pair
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

/-- Only the ratios at two marks sharing a pair are compared. -/
theorem per_pair :
    ∃ C : ℕ, ∀ n : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α],
      1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ (A : α → Site R3), Skew A → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ d h : Finset α → ℝ, ∀ M : Finset (Finset α), (∀ i ∈ M, Paths.Eligible A d h k i) →
      ∀ a : α × α → ℝ, (∀ i ∈ M, ∀ e ∈ two i,
        1 ≤ a e ∧ a e ≤ d i/h i ∧ d i/h i ≤ 2*(a e)^2) →
        M.card ≤ (support M).card * 2^((logStar n+2)^C) := by
  obtain ⟨C,c⟩ := weighted
  refine ⟨C,?_⟩
  intro n α _ _ s l L sk k pk cap d h M v a t
  have p := c n s l L sk k pk cap d h M v (fun e => {a e})
    (fun _ m e b => ⟨a e,mem_singleton_self _,t _ m _ b⟩)
  simpa using p

end
end Voronoi.SquareBand
