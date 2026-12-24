import Voronoi.Ranges.Combined

/-!
# Two powers of the double logarithm

The price per supporting pair for triples uses one power and an
arbitrary fixed iteration of the logarithm. Removing pairs to count
quartets squares this estimate. We choose the iteration depth before
the proof so that the last factor still occurs to the first power.
-/

namespace Voronoi

/-- For arbitrary affine lines in Euclidean three-space the combined
number of connected features, minimizing line memberships and directed
closure incidences is at most quadratic times the square of a double
logarithm and an arbitrarily high fixed iterate of the logarithm. -/
theorem line_voronoi_iterated_sum (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card : ℝ)^2 * (lineLog 2 L.card)^2 * lineLog r L.card := by
  exact Ranges.combined r

end Voronoi
