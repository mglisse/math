import Voronoi.Staircase.Estimate
import Voronoi.Recursive.Density

/-!
# A uniform repetition bound under the sparse graph test
-/

namespace Voronoi.Staircase

open Finset Towers Ledger Recursive
open scoped Classical
noncomputable section

variable {a b c d k l h n m j i r s t : ℕ}

open Timeline
open Repetition (bits)

/-- The same K works for every number of cuts and every list length. -/
theorem density :
    ∃ K : ℕ, ∀ b : ℕ, ∀ ⦃α ι : Type⦄ [Fintype α] [LinearOrder ι]
      {U : Finset (α × α)} {A : α × α → Finset ι}
      {P : α → Finset ι} {T : Finset ι} {D : ℕ},
      Inside U A T → Valid P T → (∀ F ⊆ U, Many F A b → Sparse F D) →
      Charged U A P →
      mass U A ≤ 2^2^(K * ((bits b + logStar T.card + 1)*(logStar T.card + 1))) *
        (U.card + D*Timeline.weight P) := by
  obtain ⟨K,e⟩ := Staircase.estimate
  refine ⟨K,?_⟩
  intro b α ι _ _ U A P T D inside valid lim charged
  rw [mul_add _ U.card,← mul_assoc _ D (Timeline.weight P)]
  exact e b T.card le_rfl inside valid (fun F h m => weighted (lim _ h m)) charged

end
end Voronoi.Staircase
