import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Computability.Ackermann
import Mathlib.Data.Nat.Lattice

namespace Voronoi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- All the sites attaining the smallest Euclidean distance, ties included. -/
def nearestLines (L : Finset (AffineSubspace ℝ E)) (x : E) : Set (AffineSubspace ℝ E) :=
  {i | i ∈ L ∧ ∀ j ∈ L, Metric.infDist x (i : Set E) ≤ Metric.infDist x (j : Set E)}

/-- One feature for each connected component on which the set of nearest lines
is exactly prescribed. Every point belongs to one feature. -/
def lineDiagram (L : Finset (AffineSubspace ℝ E)) : Set (Set E) :=
  {C | ∃ x : E, C = connectedComponentIn {y | nearestLines L y = nearestLines L x} x}

end Voronoi

namespace Voronoi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pairwise skew lines, with affinely independent contact points
on every empty sphere. In three dimensions this requires at most four
nearest lines at each point, with noncoplanar feet in case of four. -/
def lineGeneralPosition (L : Finset (AffineSubspace ℝ E)) : Prop :=
  (L : Set (AffineSubspace ℝ E)).Pairwise
    (fun i j => Disjoint (i : Set E) (j : Set E) ∧ ¬ i.Parallel j) ∧
  ∃ h : ∀ i ∈ L, Nonempty (i : AffineSubspace ℝ E),
    ∀ x : E, AffineIndependent ℝ (fun i : nearestLines L x =>
      letI := h i.val i.property.1
      (EuclideanGeometry.orthogonalProjection i.val x : E))

end Voronoi

namespace Voronoi.Lower

/-- The diagonal inverse used in our lower bound. Indices start at zero. -/
noncomputable def inverseAckermann (n : ℕ) : ℕ := sInf {k : ℕ | n ≤ ack k k}

end Voronoi.Lower

namespace Voronoi
open Lower

/-- The same order of growth is necessary for vertices alone, and for
distinct triples and quartets of labels even when each is counted once. -/
theorem line_voronoi_vertices_lower :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
      L.card = n ∧ (∀ i ∈ L, Module.finrank ℝ i.direction = 1) ∧
        lineGeneralPosition L ∧
        n^2*inverseAckermann n ≤ 30*{x | (nearestLines L x).ncard = 4}.ncard ∧
        {x | (nearestLines L x).ncard = 4}.ncard ≤ (lineDiagram L).ncard ∧
        ∀ t : ℕ, t = 3 ∨ t = 4 →
          n^2*inverseAckermann n ≤ 90*{S : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) |
            S.ncard = t ∧ ∃ x, nearestLines L x = S}.ncard := by
  sorry

end Voronoi
