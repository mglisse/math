import Voronoi.LogStar.Pairs

/-!
# A single bound in terms of iterated logarithm

The height parameter is the smallest number of binary logarithms
needed to bring the argument down to one. See LOGSTAR.md.
-/

namespace Voronoi

/-- For arbitrary affine lines in Euclidean three-space the combined
number of connected features, minimizing line memberships and directed
closure incidences is at most quadratic times a triple exponential
in the iterated logarithm, with one absolute constant. -/
theorem line_voronoi_log_star :
    ∃ C : ℕ, ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      (lineDiagram L).ncard + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        L.card^2 * 2^2^2^(C*(Towers.logStar L.card+1)) := by
  exact LogStar.combined

end Voronoi
