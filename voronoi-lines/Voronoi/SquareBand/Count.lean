import Voronoi.SquareBand.Monotone
import Voronoi.DiameterBand.Count

/-!
# The uniform estimates for exact nearest triples and quartets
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

theorem square :
    ∃ C : ℕ, ∀ n : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α],
      1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ (A : α → Site R3), Skew A → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ d h : Finset α → ℝ, ∀ M : Finset (Finset α), (∀ i ∈ M, Paths.Eligible A d h k i) →
      (∃ a : ℝ, 0 ≤ a ∧ ∀ i ∈ M, a*d i ≤ d i^2/h i ∧ d i^2/h i ≤ 2*a^2*d i) →
        M.card ≤ (support M).card * 2^((logStar n+2)^C) :=
  DiameterBand.rule Precision.law (samples none)

theorem drops (pk : 2 ≤ K) :
    ∃ C : ℕ, ∀ n : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α],
      1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ (A : α → Site R3), Skew A → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ d h : Finset α → ℝ, ∀ M : Finset (Finset α), (∀ i ∈ M, Paths.Eligible A d h k i) →
      (∀ i ∈ M, ∀ j ∈ M, K*d i ≤ d j → d i^2/h i ≤ K*(d j^2/h j)) →
        M.card ≤ (support M).card * 2^((logStar n+2)^C) :=
  DiameterBand.rule (Stations.law K) (monotone none pk)

end
end Voronoi.SquareBand
