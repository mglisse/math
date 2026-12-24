import Voronoi.DoubleLog
import Voronoi.Needle.Tested

/-!
# A double logarithm for features, memberships and incidences

The triple estimate pays for the pairs present in each subfamily.
Deleting one color from a tested quartet preserves its tests and
introduces no new pairs. Section 3 of QUARTETS.md explains how
this gives the combined bound.
-/

namespace Voronoi

theorem AngularOrder.tested : Shadow.TripleEstimate :=
  Needle.tested (AngularOrder.triples (some Germ.limit))

/-- For arbitrary affine lines in Euclidean three-space the combined
number of connected features, minimizing line memberships and directed
closure incidences is at most quadratic times a fixed power of one
plus the double logarithm. -/
theorem line_voronoi_double_log_sum :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card : ℝ)^2 * (1 + Real.log (1 + Real.log (L.card : ℝ)))^k := by
  exact Shadow.combined AngularOrder.tested

end Voronoi
