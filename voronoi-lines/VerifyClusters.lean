import Voronoi.Clusters

open scoped Classical in
example (K : ℝ) (pK : 1 ≤ K) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ nz : ∀ i : ↥L, Nonempty i.val,
    ∀ M : Finset (Finset ↥L), ∀ X : Finset ↥L → EuclideanSpace ℝ (Fin 3),
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧
      ∀ i : L, i ∈ I ↔ i.val ∈ L ∧ ∀ j ∈ L,
        Metric.infDist (X I) (i.val : Set _) ≤ Metric.infDist (X I) (j : Set _)) →
    let q := fun (I : Finset ↥L) (i : ↥L) =>
      letI := nz i
      (EuclideanGeometry.orthogonalProjection i.val (X I) : EuclideanSpace ℝ (Fin 3))
    let d := fun I : Finset ↥L => Metric.diam (q I '' (I : Set ↥L))
    let H := fun (I : Finset ↥L) (i j : ↥L) => Metric.infDist (q I j) (i.val : Set _)
    let h := fun I : Finset ↥L => ⨆ p : ↥I × ↥I, H I p.1.val p.2.val
    (∀ I ∈ M, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      d I ≤ K * dist (q I i) (q I j) ∨ h I ≤ K * max (H I i j) (H I j i)) →
    (∀ I ∈ M, I.card = 4 → ∃ z ∈ I, ∀ u ∈ I.erase z, ∀ v ∈ I.erase z,
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → dist (q I u) (q I v) ≤ K * dist (q I i) (q I j)) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  Voronoi.line_voronoi_clusters K pK

#print axioms Voronoi.Clusters.Anchor.segment
#print axioms Voronoi.Clusters.bounds
#print axioms Voronoi.Clusters.Patch.tree
#print axioms Voronoi.Clusters.Caps.limit
#print axioms Voronoi.Clusters.Caps.narrow
#print axioms Voronoi.Clusters.Caps.patches
#print axioms Voronoi.Clusters.Chart.placed
#print axioms Voronoi.Clusters.charts
#print axioms Voronoi.Clusters.patches
#print axioms Voronoi.Clusters.Patch.sub
#print axioms Voronoi.Clusters.Chart.sub
#print axioms Voronoi.Clusters.count
#print axioms Voronoi.Clusters.Cut.upper
#print axioms Voronoi.Clusters.Cut.short
#print axioms Voronoi.Clusters.Cut.far
#print axioms Voronoi.Clusters.Cut.ends
#print axioms Voronoi.Clusters.Cut.close
#print axioms Voronoi.Clusters.Segment.large
#print axioms Voronoi.Clusters.Segment.near
#print axioms Voronoi.Clusters.Chart.radius
#print axioms Voronoi.Clusters.length_dist
#print axioms Voronoi.Clusters.triangle
#print axioms Voronoi.Clusters.minimum
#print axioms Voronoi.Clusters.Minimum.omit
#print axioms Voronoi.Clusters.len_face
#print axioms Voronoi.Clusters.side_face
#print axioms Voronoi.Clusters.Patch.face
#print axioms Voronoi.Clusters.Patch.thin
#print axioms Voronoi.Clusters.Patch.partner
#print axioms Voronoi.Clusters.rays
#print axioms Voronoi.Clusters.reverse_side
#print axioms Voronoi.Clusters.reverse
#print axioms Voronoi.Clusters.both
#print axioms Voronoi.Clusters.Cut.away
#print axioms Voronoi.Clusters.Cut.keep
#print axioms Voronoi.Clusters.Cut.one
#print axioms Voronoi.Clusters.Cut.sep
#print axioms Voronoi.Clusters.Cut.mate
#print axioms Voronoi.Clusters.Cut.anchor
#print axioms Voronoi.Clusters.Cut.width
#print axioms Voronoi.Clusters.base_big
#print axioms Voronoi.Clusters.cost_big
#print axioms Voronoi.Clusters.cost_low
#print axioms Voronoi.Clusters.Anchor.lo
#print axioms Voronoi.Clusters.Anchor.top
#print axioms Voronoi.Clusters.Anchor.bottom
#print axioms Voronoi.Clusters.Cut.sub
#print axioms Voronoi.Clusters.build
#print axioms Voronoi.Clusters.selected
#print axioms Voronoi.Clusters.moved_side
#print axioms Voronoi.Clusters.moved_len
#print axioms Voronoi.Clusters.shifted
#print axioms Voronoi.Clusters.moved_long
#print axioms Voronoi.Clusters.Chart.short
#print axioms Voronoi.Clusters.Chart.ready
#print axioms Voronoi.Clusters.Chart.long
#print axioms Voronoi.Chords.all_chords
#print axioms Voronoi.ShortPairs.four
#print axioms Voronoi.ShortPairs.radius
#print axioms Voronoi.ShortPairs.Factor.ready
#print axioms Voronoi.Branches.by_color
#print axioms Voronoi.SpatialTree.Node.rings
#print axioms Voronoi.TwoScales.count
#print axioms Voronoi.line_voronoi_clusters
