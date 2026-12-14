import Voronoi.Exposure
import Voronoi.Repetition.Combined

/-!
# Two logarithmic factors and a power of the iterated logarithm
-/

namespace Voronoi

/-- For arbitrary affine lines the loss after two logarithms is at
most a fixed power of the iterated logarithm. This bound includes all
nearest-line memberships and ordered closure incidences. -/
theorem line_voronoi_loglog :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card:ℝ)^2 * (1 + Real.log (L.card:ℝ))^2 *
          (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  Repetition.diagrams Short.budget (Exposure.tested_budget Germ.limit)

end Voronoi
