import Voronoi.Diagram
import Mathlib.Geometry.Euclidean.Projection

/-!
# General position for nearest lines in terms of orthogonal projections
-/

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
