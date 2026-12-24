import Voronoi.Cylinder

open scoped Classical in
example :
    ∃ (ε K : ℝ) (m C : ℕ), 0 < ε ∧ ε ≤ 1/100 ∧ 2 ≤ K ∧ 1 ≤ m ∧ 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ nz : ∀ i : ↥L, Nonempty i.val,
    ∀ O N : EuclideanSpace ℝ (Fin 3), ‖N‖ = 1 →
    ∀ H : ℝ, 0 < H →
    ∀ l u : Fin m → ℝ, (∀ k, 0 < l k) → (∀ k, l k ≤ u k) → (∀ k, u k ≤ ε) →
    (∀ ⦃k j⦄, k < j → K*u k ≤ l j) →
    ∀ E : Finset (↥L × ↥L),
    let q := fun (i : ↥L) (X : EuclideanSpace ℝ (Fin 3)) =>
      letI := nz i
      (EuclideanGeometry.orthogonalProjection i.val X : EuclideanSpace ℝ (Fin 3))
    (∀ e ∈ E, e.1 ≠ e.2 ∧ ∀ k, ∃ X : EuclideanSpace ℝ (Fin 3),
      let r := dist X (q e.1 X)
      let θ := dist (r⁻¹ • (X-q e.1 X)) N
      0 < r ∧ θ ∈ Set.Icc (l k) (u k) ∧
      (∀ i : ↥L, (∀ j : ↥L, Metric.infDist X (i.val : Set _) ≤ Metric.infDist X (j.val : Set _)) ↔
        i = e.1 ∨ i = e.2) ∧
      r*θ ≤ H ∧ dist (q e.1 X) O ≤ H ∧ H*dist (q e.2 X) (q e.1 X) ≤ ε*(r*θ)^2) →
    E.card ≤ C * L.card :=
  Voronoi.line_voronoi_cylinder

#print axioms Voronoi.Axial.Limit.compare
#print axioms Voronoi.Axial.middle_height
#print axioms Voronoi.Axial.Track.blocking
#print axioms Voronoi.Axial.crossing
#print axioms Voronoi.Axial.formula
#print axioms Voronoi.Axial.Windows.choose
#print axioms Voronoi.Axial.Duel.impossible
#print axioms Voronoi.Axial.Contest.impossible
#print axioms Voronoi.Departure.Pair.angle
#print axioms Voronoi.Departure.Pair.small_tie
#print axioms Voronoi.Departure.forward
#print axioms Voronoi.Axial.edge_count
#print axioms Voronoi.Cylinder.foot_foot
#print axioms Voronoi.Cylinder.travel_from
#print axioms Voronoi.Cylinder.offset_from
#print axioms Voronoi.Cylinder.Contact.projection
#print axioms Voronoi.Cylinder.Contact.spread
#print axioms Voronoi.Cylinder.Contact.travel_bound
#print axioms Voronoi.Cylinder.Contact.origin
#print axioms Voronoi.Cylinder.Contact.reverse_origin
#print axioms Voronoi.Cylinder.Contact.later
#print axioms Voronoi.Cylinder.Contact.earlier
#print axioms Voronoi.Cylinder.difference
#print axioms Voronoi.Cylinder.Contact.shift
#print axioms Voronoi.Cylinder.Contact.coords
#print axioms Voronoi.Cylinder.Contact.hit
#print axioms Voronoi.Cylinder.Contact.left
#print axioms Voronoi.Cylinder.Contact.right
#print axioms Voronoi.Cylinder.Chart.regular
#print axioms Voronoi.Cylinder.Chart.rotate
#print axioms Voronoi.Cylinder.Chart.before
#print axioms Voronoi.Cylinder.Review.different
#print axioms Voronoi.Cylinder.Review.paths
#print axioms Voronoi.Cylinder.Review.duel
#print axioms Voronoi.Cylinder.Review.exclude
#print axioms Voronoi.Cylinder.Chart.edges
#print axioms Voronoi.Cylinder.Code.axis
#print axioms Voronoi.Cylinder.Code.event
#print axioms Voronoi.Cylinder.framed
#print axioms Voronoi.Cylinder.count
#print axioms Voronoi.Cylinder.measure
#print axioms Voronoi.Cylinder.Across.step
#print axioms Voronoi.Cylinder.Across.perturb
#print axioms Voronoi.Cylinder.directed
#print axioms Voronoi.Cylinder.arbitrary
#print axioms Voronoi.line_voronoi_cylinder
