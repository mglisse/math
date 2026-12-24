import Voronoi.Opposite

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
      ∃ u ∈ j.val.direction, ∃ v ∈ i.val.direction,
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        ((h I * dist (q I i) (q I j) ≤ K * max (H I i j) (H I j i) * d I ∧
          min ‖u-v‖ ‖u+v‖ * d I ≤ K * max (H I i j) (H I j i)) ∨
         h I ≤ K * min ‖u-v‖ ‖u+v‖ * d I)) →
    (∀ I ∈ M, I.card = 4 → ∃ z ∈ I, ∀ u ∈ I.erase z, ∀ v ∈ I.erase z,
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → dist (q I u) (q I v) ≤ K * dist (q I i) (q I j)) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  Voronoi.line_voronoi_short_directions K pK

#print axioms Voronoi.Opposite.Inner.visit
#print axioms Voronoi.Opposite.short_test
#print axioms Voronoi.Opposite.Test.ordered
#print axioms Voronoi.Opposite.Test.views
#print axioms Voronoi.Opposite.Test.move
#print axioms Voronoi.Opposite.Test.covered
#print axioms Voronoi.Opposite.Test.reach
#print axioms Voronoi.Opposite.Jump.turn_cost
#print axioms Voronoi.Opposite.Jump.gap
#print axioms Voronoi.Opposite.Jump.rates
#print axioms Voronoi.Opposite.Jump.radii
#print axioms Voronoi.Opposite.Jump.impossible
#print axioms Voronoi.Opposite.Visit.heavy
#print axioms Voronoi.Opposite.Test.pd
#print axioms Voronoi.Opposite.Test.pr
#print axioms Voronoi.Opposite.Test.pt
#print axioms Voronoi.Opposite.Test.pm
#print axioms Voronoi.Opposite.Test.ps
#print axioms Voronoi.Opposite.Test.strong
#print axioms Voronoi.Opposite.Test.radius
#print axioms Voronoi.Opposite.Jump.cost
#print axioms Voronoi.Opposite.Jump.far
#print axioms Voronoi.Opposite.Visit.promote
#print axioms Voronoi.Opposite.square
#print axioms Voronoi.Opposite.tangent
#print axioms Voronoi.Opposite.opposite
#print axioms Voronoi.Opposite.Test.ready
#print axioms Voronoi.Opposite.axes
#print axioms Voronoi.Opposite.slope_rate
#print axioms Voronoi.Opposite.turn
#print axioms Voronoi.ShortPairs.own_sign
#print axioms Voronoi.ShortPairs.other_sign
#print axioms Voronoi.ShortPairs.return_turn
#print axioms Voronoi.Chords.Aligned.bound
#print axioms Voronoi.Chords.Aligned.long
#print axioms Voronoi.Chords.Direct.long
#print axioms Voronoi.Chords.Long.forbid
#print axioms Voronoi.Chords.RayGrid.split
#print axioms Voronoi.Soft.covers
#print axioms Voronoi.Soft.Chart.narrow
#print axioms Voronoi.Soft.Chart.short
#print axioms Voronoi.Soft.Chart.opposite
#print axioms Voronoi.Soft.Chart.covered
#print axioms Voronoi.Soft.Chart.inner
#print axioms Voronoi.Soft.Threshold.pk
#print axioms Voronoi.Soft.Threshold.raised
#print axioms Voronoi.Soft.Threshold.steady
#print axioms Voronoi.Soft.both
#print axioms Voronoi.Soft.Chart.radius
#print axioms Voronoi.Soft.Chart.placed
#print axioms Voronoi.Soft.Chart.outer
#print axioms Voronoi.Soft.rays
#print axioms Voronoi.Soft.Caps.patches
#print axioms Voronoi.Soft.patches
#print axioms Voronoi.Soft.build
#print axioms Voronoi.Soft.selected
#print axioms Voronoi.Soft.count
#print axioms Voronoi.line_voronoi_short_directions
