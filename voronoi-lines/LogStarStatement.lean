import Mathlib.Data.Nat.Hyperoperation
import Mathlib.Data.Nat.Lattice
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

/-- Count a minimizing line once per connected feature carrying its label. -/
def lineMemberships (L : Finset (AffineSubspace ℝ E)) : Set (Set E × AffineSubspace ℝ E) :=
  {p | p.1 ∈ lineDiagram L ∧ ∃ x ∈ p.1, p.2 ∈ nearestLines L x}

/-- An ordered pair of features such that the closure of the first meets the
second. This includes the diagonal and allows partial incidences. -/
def lineIncidences (L : Finset (AffineSubspace ℝ E)) : Set (Set E × Set E) :=
  {p | p.1 ∈ lineDiagram L ∧ p.2 ∈ lineDiagram L ∧ ∃ x ∈ p.2, x ∈ closure p.1}

namespace Towers

noncomputable section

def tower (n : ℕ) := hyperoperation 4 2 n

/-- Number of binary logarithms needed to reach at most one. -/
def logStar (n : ℕ) := sInf {j : ℕ | n ≤ tower j}

end
end Towers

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
  sorry

end Voronoi
