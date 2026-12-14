import Voronoi.Exponent.AngularDecomposition

/-!
# Near-quadratic bound on the number of exact triples and quartets

All geometric tests and all uniformity assertions are theorems here.
The positive constant in each estimate depends only on ε.
-/

namespace Voronoi.Exponent

open RealAlgebra.Context Nearest Count

theorem uniformity : Uniformity R3 :=
  ⟨fun q _ => lifted q,fun q _ => angular q,fun q _ => mixed q,
   fun q _ => high q,fun q _ => annular q⟩

/-- Equation (3). The support lists each pair just once, in increasing order. -/
theorem exact_support {ε : ℝ} (pos : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ M : Finset (Finset α), Family L M k →
      (M.card:ℝ) ≤ (support M).card * (D*(Fintype.card α:ℝ)^ε) :=
  supported (uniformity.tests Frame.euclidean) pos

/-- The different sets of exactly three (k=1) or four (k=2) nearest
labels, without any restriction on higher ties elsewhere. -/
theorem exact_sets {ε : ℝ} (pos : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ {α : Type} [Fintype α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ((realized L k).card:ℝ) ≤ D*(Fintype.card α:ℝ)^((2:ℝ)+ε) := by
  obtain ⟨D,p,h⟩ := uniformity.exact_sets pos
  refine ⟨D,p,?_⟩
  intro α _ n L sk k pk b
  letI : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  exact h n L sk k pk b

end Voronoi.Exponent
