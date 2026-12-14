import Voronoi.Transverse.Plan
import Voronoi.Short.Marks
import Voronoi.AngularScale.Angles
import Voronoi.LinearSlice.Motion

/-!
# Separated directions and contacts with unrestricted radii and diameters
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {α : Type} {τ ε : ℝ}

/-- The projections must be separated relative to their diameter.
The direction condition only compares lines participating in the same mark. -/
def quality (L : α → Site R3) (τ : ℝ) (i : Finset α) (X : R3) (d : ℝ) : Prop :=
  ∀ x ∈ i, ∀ y ∈ i, x ≠ y →
    |inner ℝ (L x).u (L y).u| ≤ 1-τ ∧ τ*d ≤ dist ((L x).foot X) ((L y).foot X)

/-- The set of witnesses can be any subfamily of the qualifying exact
triples, or any subfamily of the qualifying exact quartets. -/
theorem separated_pairs (pt : 0 < τ) (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ A : Finset (Finset α),
      (∀ i ∈ A, i.card = k+2 ∧ ∃ X r d, Mark L i X r d ∧ quality L τ i X d) →
      (A.card:ℝ) ≤ C * (support A).card * (1+Real.log (Fintype.card α:ℝ))^ε := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  obtain ⟨C,c,t⟩ := (count V P pt).support_bound pos
  refine ⟨C,c,?_⟩
  intro α _ _ n L sk k pk cap A g
  obtain ⟨U,sub,many,s,w⟩ := color_marks sk cap (Q:=quality L τ) g
  exact t n sk pk cap A ⟨U,sub,many,s,w⟩

end
end Voronoi.Transverse
