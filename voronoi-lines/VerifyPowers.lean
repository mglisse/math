import Voronoi.Powers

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
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧
      ∀ i : L, i ∈ I ↔ i.val ∈ L ∧ ∀ j ∈ L,
        Metric.infDist (X I) (i.val : Set _) ≤ Metric.infDist (X I) (j : Set _)) →
    let q := fun (I : Finset ↥L) (i : ↥L) =>
      letI := nz i
      (EuclideanGeometry.orthogonalProjection i.val (X I) : EuclideanSpace ℝ (Fin 3))
    let d := fun I : Finset ↥L => Metric.diam (q I '' (I : Set ↥L))
    let H := fun (I : Finset ↥L) (i j : ↥L) => Metric.infDist (q I j) (i.val : Set _)
    let W := fun (I : Finset ↥L) (i j : ↥L) => max (H I i j) (H I j i)
    ∀ k : ℕ, (∀ I ∈ M, ∃ R : ℝ, 2 ≤ R ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      R * W I i j ≤ 2 * dist (q I i) (q I j) ∧ d I ≤ R^k * W I i j) →
    (M.card : ℝ) ≤ C * (((Nat.log 2 k+3 : ℕ) : ℝ) * (M.biUnion fun I => I.powersetCard 2).card) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^j :=
  Voronoi.line_voronoi_width_powers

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
    ∀ k : ℕ, (∀ I ∈ M, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      2 * dist (q I i) (q I j) < d I → d I ≤ (2*d I/h I)^k * W I i j) →
    (M.card : ℝ) ≤ C * (((Nat.log 2 (k+5)+4 : ℕ) : ℝ) * (M.biUnion fun I => I.powersetCard 2).card) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^j :=
  Voronoi.line_voronoi_triple_widths

#print axioms Voronoi.line_voronoi_triple_widths
#print axioms Voronoi.line_voronoi_width_powers
#print axioms Voronoi.Guard.Pays.either
#print axioms Voronoi.Guard.Pays.layers
#print axioms Voronoi.Breadth.normal_cost
#print axioms Voronoi.Paths.direction_cost
#print axioms Voronoi.Flight.facing_cost
#print axioms Voronoi.Flight.narrow_cost
#print axioms Voronoi.Flight.reduce_cost


#print axioms Voronoi.Powers.rate_slow
#print axioms Voronoi.Powers.Rows.test
#print axioms Voronoi.Powers.angles
#print axioms Voronoi.Powers.fee_slow
#print axioms Voronoi.Powers.pinned
#print axioms Voronoi.Powers.located
#print axioms Voronoi.Powers.slow
#print axioms Voronoi.Powers.blocks
#print axioms Voronoi.Powers.prepare
#print axioms Voronoi.Powers.translated
#print axioms Voronoi.Powers.Bounds.plan
#print axioms Voronoi.Powers.Plan.shift
#print axioms Voronoi.Powers.Segment.scan
#print axioms Voronoi.Powers.Bounds.cover
#print axioms Voronoi.Powers.by_cover
#print axioms Voronoi.Powers.Ready.shift
#print axioms Voronoi.Powers.Ready.predict
#print axioms Voronoi.Powers.Bounds.sub
#print axioms Voronoi.Powers.stable
#print axioms Voronoi.Powers.Bounds.shift
#print axioms Voronoi.Powers.Bounds.of_pairs
#print axioms Voronoi.Powers.top_shift
#print axioms Voronoi.Powers.width_le
#print axioms Voronoi.Powers.Bounds.change
#print axioms Voronoi.Powers.Bounds.grow
#print axioms Voronoi.Powers.Bounds.together
#print axioms Voronoi.Powers.flip
#print axioms Voronoi.Powers.short
#print axioms Voronoi.Powers.enough
#print axioms Voronoi.Powers.choose_color
#print axioms Voronoi.Powers.colors
#print axioms Voronoi.Powers.uniform
#print axioms Voronoi.Powers.index
#print axioms Voronoi.Powers.of_power
#print axioms Voronoi.Powers.projected_gap
#print axioms Voronoi.Powers.inclined
#print axioms Voronoi.Powers.gap_length
#print axioms Voronoi.Powers.residual
#print axioms Voronoi.Powers.weak_of_failure
#print axioms Voronoi.Powers.obstruction
#print axioms Voronoi.Powers.protect
#print axioms Voronoi.Powers.agree
#print axioms Voronoi.Powers.parts
#print axioms Voronoi.Powers.meeting
#print axioms Voronoi.Powers.inside
#print axioms Voronoi.Powers.overlap
#print axioms Voronoi.Powers.fits
#print axioms Voronoi.Powers.segment
#print axioms Voronoi.Powers.tree
#print axioms Voronoi.Powers.Segment.inside
#print axioms Voronoi.Powers.inner_placed
#print axioms Voronoi.Powers.Cover.carry
#print axioms Voronoi.Powers.by_paths
#print axioms Voronoi.Powers.framed
#print axioms Voronoi.Powers.sufficient
#print axioms Voronoi.Powers.ranges
#print axioms Voronoi.Powers.ratio_low
#print axioms Voronoi.Powers.long_power
#print axioms Voronoi.Powers.all_pairs
#print axioms Voronoi.Powers.few
#print axioms Voronoi.Powers.Ready.small
#print axioms Voronoi.Powers.Ready.near
#print axioms Voronoi.Powers.Ready.long
#print axioms Voronoi.Powers.Ready.remote
#print axioms Voronoi.Powers.Ready.radius
#print axioms Voronoi.Powers.Ready.across
#print axioms Voronoi.Powers.Rings.gaps
#print axioms Voronoi.Powers.expense_slow
#print axioms Voronoi.Powers.graph
#print axioms Voronoi.Powers.Rows.far
#print axioms Voronoi.Powers.Rows.gaps
#print axioms Voronoi.Powers.Rows.move
#print axioms Voronoi.Powers.Rows.advance
#print axioms Voronoi.Powers.Rows.local_order
#print axioms Voronoi.Powers.base
#print axioms Voronoi.Powers.pos
#print axioms Voronoi.Powers.inc
#print axioms Voronoi.Powers.large
#print axioms Voronoi.Powers.above
#print axioms Voronoi.Powers.thick
#print axioms Voronoi.Powers.jump
#print axioms Voronoi.Powers.price
#print axioms Voronoi.Powers.tables
#print axioms Voronoi.Powers.steps
#print axioms Voronoi.Powers.limit_self
#print axioms Voronoi.Powers.Bounds.upper
#print axioms Voronoi.Powers.Bounds.angle
#print axioms Voronoi.Powers.Bounds.pressure
#print axioms Voronoi.Powers.Bounds.high
#print axioms Voronoi.Powers.blend
#print axioms Voronoi.Powers.either
#print axioms Voronoi.Powers.keep
#print axioms Voronoi.Powers.compare
#print axioms Voronoi.Powers.valid
#print axioms Voronoi.Powers.swap
#print axioms Voronoi.Powers.same
#print axioms Voronoi.Powers.one_pair
#print axioms Voronoi.Powers.unique
#print axioms Voronoi.Powers.symmetry
#print axioms Voronoi.Powers.weak_swap
#print axioms Voronoi.Powers.Weak.near
#print axioms Voronoi.Powers.weak_same
#print axioms Voronoi.Powers.weak_unique
#print axioms Voronoi.Powers.weak_long
