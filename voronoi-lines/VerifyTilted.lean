import Voronoi.Tilted

open scoped Classical in
example :
    ∃ (C : ℝ) (j : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ nz : ∀ i : ↥L, Nonempty i.val,
    ∀ M : Finset (Finset ↥L), ∀ X : Finset ↥L → EuclideanSpace ℝ (Fin 3),
    (∀ I ∈ M, I.card = 3 ∧
      ∀ i : L, i ∈ I ↔ i.val ∈ L ∧ ∀ j ∈ L,
        Metric.infDist (X I) (i.val : Set _) ≤ Metric.infDist (X I) (j : Set _)) →
    let q := fun (I : Finset ↥L) (i : ↥L) =>
      letI := nz i
      (EuclideanGeometry.orthogonalProjection i.val (X I) : EuclideanSpace ℝ (Fin 3))
    let d := fun I : Finset ↥L => Metric.diam (q I '' (I : Set ↥L))
    let H := fun (I : Finset ↥L) (i j : ↥L) => Metric.infDist (q I j) (i.val : Set _)
    let W := fun (I : Finset ↥L) (i j : ↥L) => max (H I i j) (H I j i)
    let h := fun I : Finset ↥L => ⨆ p : ↥I × ↥I, H I p.1.val p.2.val
    ∀ k : ℕ, 1 ≤ k → (∀ I ∈ M, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      2 * dist (q I i) (q I j) < d I →
      d I ≤ (2*d I/h I)^k * W I i j ∨
      ∃ u ∈ i.val.direction, ∃ v ∈ j.val.direction, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        1 ≤ (2*d I/h I)^k * min ‖u-v‖ ‖u+v‖) →
    (M.card : ℝ) ≤ C * (((Nat.log 2 (2*k+105)+4 : ℕ) : ℝ) * (M.biUnion fun I => I.powersetCard 2).card) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^j :=
  Voronoi.line_voronoi_triple_angles

#print axioms Voronoi.line_voronoi_triple_angles
#print axioms Voronoi.Stations.extract_if
#print axioms Voronoi.Powers.by_cover
#print axioms Voronoi.Tilted.Located.diameter
#print axioms Voronoi.Tilted.Located.fine
#print axioms Voronoi.Tilted.Located.coarse
#print axioms Voronoi.Tilted.between
#print axioms Voronoi.Tilted.colors
#print axioms Voronoi.Tilted.fee_pos
#print axioms Voronoi.Tilted.comparison
#print axioms Voronoi.Tilted.last
#print axioms Voronoi.Tilted.framed
#print axioms Voronoi.Tilted.count
#print axioms Voronoi.Tilted.measured
#print axioms Voronoi.Tilted.Data.one
#print axioms Voronoi.Tilted.Data.slope
#print axioms Voronoi.Tilted.Data.small
#print axioms Voronoi.Tilted.Data.short
#print axioms Voronoi.Tilted.Data.routes
#print axioms Voronoi.Tilted.indices
#print axioms Voronoi.Tilted.Located.small_cell
#print axioms Voronoi.Tilted.Located.meeting
#print axioms Voronoi.Tilted.ends
#print axioms Voronoi.Tilted.Located.near
#print axioms Voronoi.Tilted.Located.distance
#print axioms Voronoi.Tilted.Located.sides
#print axioms Voronoi.Tilted.Located.width_change
#print axioms Voronoi.Tilted.palette
#print axioms Voronoi.Tilted.overlap
#print axioms Voronoi.Tilted.cover
#print axioms Voronoi.Tilted.partition
#print axioms Voronoi.Tilted.plan
#print axioms Voronoi.Tilted.trail
#print axioms Voronoi.Tilted.Located.shift
#print axioms Voronoi.Tilted.Located.probe
#print axioms Voronoi.Tilted.Located.separation
#print axioms Voronoi.Tilted.Located.radius
#print axioms Voronoi.Tilted.Located.turn
#print axioms Voronoi.Tilted.Residual.data
#print axioms Voronoi.Tilted.Residual.cover
#print axioms Voronoi.Tilted.Range.of_gap
#print axioms Voronoi.Tilted.Rule.sub
#print axioms Voronoi.Tilted.stable
#print axioms Voronoi.Tilted.Rule.angle
#print axioms Voronoi.Tilted.tiny
#print axioms Voronoi.Tilted.fails
#print axioms Voronoi.Tilted.track
#print axioms Voronoi.Tilted.tree
