import Voronoi.Lengths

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
    let h := fun I : Finset ↥L => ⨆ p : ↥I × ↥I, H I p.1.val p.2.val
    ∀ k : ℕ, (∀ I ∈ M, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      2 * dist (q I i) (q I j) < d I →
      d I ≤ (2*d I/h I)^k * dist (q I i) (q I j)) →
    (M.card : ℝ) ≤ C * ((((Nat.log 2 (k+1)+1) : ℕ) : ℝ) *
      (M.biUnion fun I => I.powersetCard 2).card) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^j :=
  Voronoi.line_voronoi_triple_lengths

#print axioms Voronoi.line_voronoi_triple_lengths
#print axioms Voronoi.Accounts.count
#print axioms Voronoi.Annular.count
#print axioms Voronoi.Guides.estimate
#print axioms Voronoi.Markers.count
#print axioms Voronoi.Beacons.exclude
#print axioms Voronoi.Barriers.Bin.exclude
#print axioms Voronoi.Lengths.units
#print axioms Voronoi.Lengths.choose
#print axioms Voronoi.Lengths.Range.big
#print axioms Voronoi.Lengths.Range.lower
#print axioms Voronoi.Lengths.jump
#print axioms Voronoi.Lengths.times
#print axioms Voronoi.Lengths.bands
#print axioms Voronoi.Lengths.framed
#print axioms Voronoi.Lengths.count
#print axioms Voronoi.Lengths.Residual.routes
#print axioms Voronoi.Lengths.Residual.range
#print axioms Voronoi.Lengths.Residual.visit
#print axioms Voronoi.Lengths.Residual.both
#print axioms Voronoi.Lengths.Residual.entry
#print axioms Voronoi.Lengths.classes
#print axioms Voronoi.Lengths.fee_pos
#print axioms Voronoi.Lengths.first
#print axioms Voronoi.Lengths.index
#print axioms Voronoi.Lengths.last
#print axioms Voronoi.Lengths.bound
#print axioms Voronoi.Lengths.smaller
#print axioms Voronoi.Lengths.roles
#print axioms Voronoi.Lengths.Roles.flip
#print axioms Voronoi.Lengths.Roles.short
#print axioms Voronoi.Lengths.Roles.long
#print axioms Voronoi.Lengths.Roles.wide
#print axioms Voronoi.Lengths.Rule.sub
#print axioms Voronoi.Lengths.stable
#print axioms Voronoi.Lengths.compare
#print axioms Voronoi.Lengths.shorter
#print axioms Voronoi.Lengths.thinner
#print axioms Voronoi.Lengths.partition
#print axioms Voronoi.Lengths.sub_hit
#print axioms Voronoi.Lengths.sub_routes
#print axioms Voronoi.Lengths.sub_entry
