import Voronoi.Windows.Caps

/-!
# Counting exact triples and quartets with bounded decreases in both derived lengths
-/

namespace Voronoi
open scoped Classical

/-- The contact diameter is d, and h is the largest distance from any
one of the contacts to any of the winning lines. The constants depend only
on K. When the diameter increases by a factor of at least K, neither h
nor the pressure scale d²/h may drop by more than a factor K. -/
theorem line_voronoi_windows {K : ℝ} (pk : 2 ≤ K) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ nz : ∀ i : ↥L, Nonempty i.val,
    ∀ M : Finset (Finset ↥L), ∀ X : Finset ↥L → EuclideanSpace ℝ (Fin 3),
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧
      ∀ i : L, i ∈ I ↔ i.val ∈ nearestLines L (X I)) →
    let q := fun (I : Finset ↥L) (i : ↥L) =>
      letI := nz i
      (EuclideanGeometry.orthogonalProjection i.val (X I) : EuclideanSpace ℝ (Fin 3))
    let d := fun I : Finset ↥L => Metric.diam (q I '' (I : Set ↥L))
    let h := fun I : Finset ↥L =>
      ⨆ p : ↥I × ↥I, Metric.infDist (q I p.2.val) (p.1.val.val : Set _)
    (∀ I ∈ M, ∀ I' ∈ M, K*d I ≤ d I' →
      h I ≤ K*h I' ∧ d I^2/h I ≤ K*(d I'^2/h I')) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  (Windows.law K).estimate (Windows.bound pk)

end Voronoi
