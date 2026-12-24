import Voronoi.AngularOrder.Result

/-!
# A double logarithm for line Voronoi diagrams

The skew triple count uses only the pairs occurring in the given
family. Sampling, deletion and the transfer to arbitrary lines are
proved in `Voronoi.Shadow`.
-/

namespace Voronoi

/-- For arbitrary affine lines in Euclidean three-space the total
number of connected features is at most quadratic times a fixed
power of one plus the double logarithm. -/
theorem line_voronoi_double_log :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧
      ((lineDiagram L).ncard : ℝ) ≤
        C * (L.card : ℝ)^2 * (1 + Real.log (1 + Real.log (L.card : ℝ)))^k := by
  exact Shadow.exact_features AngularOrder.skew

end Voronoi
