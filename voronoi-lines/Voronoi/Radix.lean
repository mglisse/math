import Voronoi.Radix.Real

/-!
# A choice of origins with several groups in each coarse cell

RADIX.md proves the grouping lemma, explains how the scale estimates
survive the new grouping and applies the count along rulings.
-/

namespace Voronoi

/-- For arbitrary affine lines in Euclidean three-space the combined
number of connected features, minimizing line memberships and directed
closure incidences is at most quadratic times the ratio of the second
and third iterated logarithms and an arbitrarily high fixed iterate. -/
theorem line_voronoi_radix_sum (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card : ℝ)^2 * lineLog 2 L.card * lineLog r L.card / lineLog 3 L.card := by
  exact Radix.combined r

end Voronoi
