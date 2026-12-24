import Voronoi.AllIterates.Pairs

/-!
# Any fixed iterate of the logarithm

The triple estimate in Latch uses two orders on the observations
of a pair. Removing quartets through one pair at a time
squares the bound per pair. One more iteration absorbs this loss.
See ALLITERATES.md for the organization of the proof.
-/

namespace Voronoi

/-- For arbitrary affine lines in Euclidean three-space the combined
number of connected features, minimizing line memberships and directed
closure incidences is at most quadratic times any fixed iterate of
the logarithm. The constant may depend on the iteration count. -/
theorem line_voronoi_all_iterates (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card : ℝ)^2 * lineLog r L.card := by
  exact AllIterates.combined r

end Voronoi
