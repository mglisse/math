import Voronoi.TransverseRows.All

/-!
# A single exponential per supporting pair for transverse triples and quartets
-/

namespace Voronoi.TransverseRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H J K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}

open Towers

/-- Each exact nearest set contains some pair of lines with a fixed
positive angle gap. The pair can vary with the set. There are no
restrictions on the radii, contact positions or their relative scales. -/
theorem per_pair (pt : 0 < τ) :
    ∃ C : ℕ, ∀ n : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α],
      1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ M : Finset (Finset α), Family L M k →
      (∀ i ∈ M, ∃ x ∈ i, ∃ y ∈ i, |inner ℝ (L x).u (L y).u| ≤ 1-τ) →
        M.card ≤ (support M).card * 2^((logStar n+2)^C) := by
  obtain ⟨C,c⟩ := DiameterBand.count (samples none (by positivity : 0 < 4/τ))
  exact ⟨C,fun n {_} _ _ a l L sk k pk cap M g h => c n a l L sk k pk cap M (retained pt a sk pk cap g h)⟩

end
end Voronoi.TransverseRows
