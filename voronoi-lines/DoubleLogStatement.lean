import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace Voronoi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- All the sites attaining the smallest Euclidean distance, ties included. -/
def nearestLines (L : Finset (AffineSubspace ℝ E)) (x : E) : Set (AffineSubspace ℝ E) :=
  {i | i ∈ L ∧ ∀ j ∈ L, Metric.infDist x (i : Set E) ≤ Metric.infDist x (j : Set E)}

/-- One feature for each connected component on which the set of nearest lines
is exactly prescribed. Every point belongs to one feature. -/
def lineDiagram (L : Finset (AffineSubspace ℝ E)) : Set (Set E) :=
  {C | ∃ x : E, C = connectedComponentIn {y | nearestLines L y = nearestLines L x} x}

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
  sorry

end Voronoi
