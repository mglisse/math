import Voronoi.Incline

open scoped Classical in
example :
    ∃ (ε K : ℝ) (m : ℕ) (C : ℝ), 0 < ε ∧ ε ≤ 1/100 ∧ 2 ≤ K ∧ 1 ≤ m ∧ 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ nz : ∀ i : ↥L, Nonempty i.val,
    ∀ O N : EuclideanSpace ℝ (Fin 3), ‖N‖ = 1 →
    ∀ H : ℝ, 0 < H →
    ∀ l u : Fin m → ℝ, (∀ k, H ≤ l k) → (∀ k, l k ≤ u k) → (∀ k, u k ≤ ε) →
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
      dist (q e.2 X) (q e.1 X) ≤ ε*r*H ∧ dist (q e.1 X) O * H ≤ ε*r*θ^2) →
    (E.card:ℝ) ≤ C * L.card * (1 + Real.log (1 + Real.log (L.card:ℝ))) :=
  Voronoi.line_voronoi_incline

#print axioms Voronoi.line_voronoi_incline
#print axioms Voronoi.Incline.bound
#print axioms Voronoi.Incline.price
#print axioms Voronoi.Incline.arbitrary
#print axioms Voronoi.Incline.Step.perturb
#print axioms Voronoi.Incline.scheduled
#print axioms Voronoi.Incline.count
#print axioms Voronoi.Incline.cluster
#print axioms Voronoi.Incline.oriented_close
#print axioms Voronoi.Incline.endpoints
#print axioms Voronoi.Incline.code_near
#print axioms Voronoi.Incline.cover
#print axioms Voronoi.Incline.Bundle.count
#print axioms Voronoi.Incline.Bundle.single
#print axioms Voronoi.Incline.Windows.valid
#print axioms Voronoi.Incline.Observation.visit
#print axioms Voronoi.Incline.Observation.contact
#print axioms Voronoi.Incline.Observation.length
#print axioms Voronoi.Incline.Observation.position
#print axioms Voronoi.Incline.Observation.coordinates
#print axioms Voronoi.Incline.Observation.components
#print axioms Voronoi.Incline.Bundle.allowance
#print axioms Voronoi.Incline.projected_length
#print axioms Voronoi.Incline.flat
#print axioms Voronoi.Incline.on_plane
#print axioms Voronoi.Incline.Observation.perpendicular
#print axioms Voronoi.Incline.spread
#print axioms Voronoi.Incline.transverse_component
#print axioms Voronoi.Incline.frame
#print axioms Voronoi.Departure.Book.Valid.count
#print axioms Voronoi.Departure.Book.Valid.path
#print axioms Voronoi.Departure.Steps.alternative
#print axioms Voronoi.Departure.Moving.stop
#print axioms Voronoi.Departure.Book.Contact.coords
#print axioms Voronoi.Departure.Pair.scaled_offset
#print axioms Voronoi.Departure.later
#print axioms Voronoi.Departure.extrapolate
#print axioms Voronoi.Departure.along_change
#print axioms Voronoi.Axial.crossing
#print axioms Voronoi.Axial.Track.blocking
#print axioms Voronoi.Postorder.Gaps.count
