import Voronoi.Diagram

/-!
# Label memberships and directed incidences of Voronoi features
-/

namespace Voronoi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Count a minimizing line once per connected feature carrying its label. -/
def lineMemberships (L : Finset (AffineSubspace ℝ E)) : Set (Set E × AffineSubspace ℝ E) :=
  {p | p.1 ∈ lineDiagram L ∧ ∃ x ∈ p.1, p.2 ∈ nearestLines L x}

/-- An ordered pair of features such that the closure of the first meets the
second. This includes the diagonal and allows partial incidences. -/
def lineIncidences (L : Finset (AffineSubspace ℝ E)) : Set (Set E × Set E) :=
  {p | p.1 ∈ lineDiagram L ∧ p.2 ∈ lineDiagram L ∧ ∃ x ∈ p.2, x ∈ closure p.1}

end Voronoi
