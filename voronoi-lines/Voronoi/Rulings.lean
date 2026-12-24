import Voronoi.Rulings.Combined

/-!
# Counting along straight rulings on a pair bisector

The proof in RULINGS.md uses a weighted count on the shadow and
the two-column lemma. The factor charged for the spatial origin is
needed only once, including in the transfer for arbitrary positions.
-/

namespace Voronoi

/-- For arbitrary affine lines in Euclidean three-space the combined
number of connected features, minimizing line memberships and directed
closure incidences is at most quadratic times a double logarithm and
an arbitrarily high fixed iterate of the logarithm. -/
theorem line_voronoi_rulings_sum (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card : ℝ)^2 * lineLog 2 L.card * lineLog r L.card := by
  exact Rulings.combined r

end Voronoi
