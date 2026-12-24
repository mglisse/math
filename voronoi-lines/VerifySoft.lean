import Voronoi.Soft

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
      d I ≤ K * dist (q I i) (q I j) ∨
      (h I * dist (q I i) (q I j) ≤ K * max (H I i j) (H I j i) * d I ∧
       ∃ u ∈ j.val.direction, ∃ v ∈ i.val.direction,
         ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ min ‖u-v‖ ‖u+v‖ * d I ≤ K * max (H I i j) (H I j i))) →
    (∀ I ∈ M, I.card = 4 → ∃ z ∈ I, ∀ u ∈ I.erase z, ∀ v ∈ I.erase z,
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → dist (q I u) (q I v) ≤ K * dist (q I i) (q I j)) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  Voronoi.line_voronoi_short_chords K pK

#print axioms Voronoi.Soft.slow
#print axioms Voronoi.Soft.blocks
#print axioms Voronoi.Soft.Caps.limit
#print axioms Voronoi.Soft.Caps.narrow
#print axioms Voronoi.Soft.Caps.patches
#print axioms Voronoi.Soft.patches
#print axioms Voronoi.Soft.factor_big
#print axioms Voronoi.Soft.Patch.sub
#print axioms Voronoi.Soft.Chart.sub
#print axioms Voronoi.Soft.count
#print axioms Voronoi.Soft.Chord.pin
#print axioms Voronoi.Soft.Chord.nearby
#print axioms Voronoi.Soft.Chord.cost
#print axioms Voronoi.Soft.Chord.cross
#print axioms Voronoi.Soft.Patch.face
#print axioms Voronoi.Soft.fixed
#print axioms Voronoi.Soft.Inner.pin
#print axioms Voronoi.Soft.short_test
#print axioms Voronoi.Soft.Lever.posH
#print axioms Voronoi.Soft.Lever.posM
#print axioms Voronoi.Soft.Lever.ps
#print axioms Voronoi.Soft.Lever.room
#print axioms Voronoi.Soft.Lever.budget
#print axioms Voronoi.Soft.Lever.err
#print axioms Voronoi.Soft.Lever.arm
#print axioms Voronoi.Soft.Chord.floor
#print axioms Voronoi.Soft.Chord.on
#print axioms Voronoi.Soft.Chord.other
#print axioms Voronoi.Soft.Meet.ps
#print axioms Voronoi.Soft.Meet.symm
#print axioms Voronoi.Soft.Meet.bound
#print axioms Voronoi.Soft.Meet.test
#print axioms Voronoi.Soft.Meet.turn
#print axioms Voronoi.Soft.encoded
#print axioms Voronoi.Soft.model_count
#print axioms Voronoi.Soft.norm_offset
#print axioms Voronoi.Soft.size_le
#print axioms Voronoi.Soft.size_shift
#print axioms Voronoi.Soft.Chord.pk
#print axioms Voronoi.Soft.Chord.pos
#print axioms Voronoi.Soft.Chord.pr
#print axioms Voronoi.Soft.Chord.pd
#print axioms Voronoi.Soft.Chord.wide
#print axioms Voronoi.Soft.Chord.unit
#print axioms Voronoi.Soft.Chord.dot
#print axioms Voronoi.Soft.Chord.perp
#print axioms Voronoi.Soft.long_test
#print axioms Voronoi.Soft.reverse
#print axioms Voronoi.Soft.both
#print axioms Voronoi.Soft.Chord.budget
#print axioms Voronoi.Soft.Chord.short_pin
#print axioms Voronoi.Soft.Patch.tree
#print axioms Voronoi.Soft.Chart.radius
#print axioms Voronoi.Soft.Chart.placed
#print axioms Voronoi.Soft.charts
#print axioms Voronoi.Soft.loss
#print axioms Voronoi.Soft.Meet.lower
#print axioms Voronoi.Soft.Meet.error_top
#print axioms Voronoi.Soft.Meet.own_width
#print axioms Voronoi.Soft.Meet.next_width
#print axioms Voronoi.Soft.Meet.radius_long
#print axioms Voronoi.Soft.Patch.partner
#print axioms Voronoi.Soft.rays
#print axioms Voronoi.Soft.Chart.ready
#print axioms Voronoi.Soft.Chart.outer
#print axioms Voronoi.Soft.Meet.repeated
#print axioms Voronoi.Soft.Meet.tight
#print axioms Voronoi.Soft.Meet.small_error
#print axioms Voronoi.Soft.Meet.radius_short
#print axioms Voronoi.Soft.build
#print axioms Voronoi.Soft.selected
#print axioms Voronoi.Soft.at_foot
#print axioms Voronoi.Soft.support
#print axioms Voronoi.Soft.Chord.own
#print axioms Voronoi.Soft.Lever.across
#print axioms Voronoi.Soft.Lever.high
#print axioms Voronoi.Soft.Lever.ready
#print axioms Voronoi.Soft.gap_eq
#print axioms Voronoi.Soft.Chord.move
#print axioms Voronoi.Soft.Chart.small
#print axioms Voronoi.Soft.Chart.chord
#print axioms Voronoi.Soft.Chart.inner
#print axioms Voronoi.Soft.Chart.lever
#print axioms Voronoi.Soft.tiny
#print axioms Voronoi.Soft.center
#print axioms Voronoi.Soft.close
#print axioms Voronoi.Soft.dot_change
#print axioms Voronoi.Soft.angle_change
#print axioms Voronoi.Chords.all_chords
#print axioms Voronoi.ShortPairs.four
#print axioms Voronoi.ShortPairs.Pin.of_wide
#print axioms Voronoi.Chords.Long.bound
#print axioms Voronoi.Chords.Parameters.price_ready
#print axioms Voronoi.Branches.by_color
#print axioms Voronoi.SpatialTree.Node.rings
#print axioms Voronoi.TwoScales.placed
#print axioms Voronoi.line_voronoi_short_chords
