import Voronoi.Flip

open scoped Classical in
example :
    ∀ (m n : ℕ) (ε K : ℝ), 0 < ε → ε ≤ 1 → 2 ≤ K →
    ∃ (ι : Type) (_ : Fintype ι) (E : Finset (ι × ι)) (A : ℝ)
      (N : EuclideanSpace ℝ (Fin 3)) (l u : Fin n → ℝ),
    Fintype.card ι = 2^m ∧ 2*E.card = m*Fintype.card ι ∧
    (∀ e ∈ E, e.1 ≠ e.2 ∧ (e.2,e.1) ∉ E) ∧
    1 < A ∧ ‖N‖ = 1 ∧ (∀ k, 0 < l k ∧ l k < u k ∧ u k ≤ ε) ∧
    (∀ ⦃k j⦄, k < j → K*u k ≤ l j) ∧
    ∀ M : ℝ, 1 ≤ M → ∃ (H : ℝ) (L : ι → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
      (v : ι → EuclideanSpace ℝ (Fin 3)) (nz : ∀ i, Nonempty (L i)),
    0 < H ∧ (∀ k, M*H < l k) ∧
    (∀ i, Module.finrank ℝ (L i).direction = 1 ∧ v i ∈ (L i).direction ∧ ‖v i‖ = 1) ∧
    (∀ i j, i ≠ j → Disjoint (L i : Set (EuclideanSpace ℝ (Fin 3))) (L j : Set (EuclideanSpace ℝ (Fin 3))) ∧
      |inner ℝ (v i) (v j)| < 1) ∧
    let q := fun i (X : EuclideanSpace ℝ (Fin 3)) =>
      letI := nz i
      (EuclideanGeometry.orthogonalProjection (L i) X : EuclideanSpace ℝ (Fin 3))
    ∀ e ∈ E, ∀ k, ∃ X : EuclideanSpace ℝ (Fin 3),
      let r := dist X (q e.1 X)
      let θ := dist (r⁻¹ • (X-q e.1 X)) N
      0 < r ∧ θ ∈ Set.Ioo (l k) (u k) ∧ ‖q e.1 X‖ < A ∧ r*θ < A ∧
      dist (q e.2 X) (q e.1 X) < ε*r*H ∧ A*H < A^3*r*θ^2 ∧
      ‖q e.1 X‖ * dist (v e.1) (v e.2) < ε*(r*θ) ∧
      ∀ i, (∀ j, Metric.infDist X (L i : Set (EuclideanSpace ℝ (Fin 3))) ≤ Metric.infDist X (L j : Set (EuclideanSpace ℝ (Fin 3)))) ↔
        i = e.1 ∨ i = e.2 :=
  Voronoi.line_voronoi_flip

#print axioms Voronoi.Flip.Hit.away
#print axioms Voronoi.Flip.Hit.chord
#print axioms Voronoi.Flip.Hit.copy
#print axioms Voronoi.Flip.Hit.hits
#print axioms Voronoi.Flip.Hit.observed
#print axioms Voronoi.Flip.Hit.ready
#print axioms Voronoi.Flip.Hit.speed
#print axioms Voronoi.Flip.Hit.station
#print axioms Voronoi.Flip.Hit.tie
#print axioms Voronoi.Flip.Hit.tilt
#print axioms Voronoi.Flip.Hit.view
#print axioms Voronoi.Flip.Hit.wins
#print axioms Voronoi.Flip.Pattern.double
#print axioms Voronoi.Flip.Pattern.oriented
#print axioms Voronoi.Flip.Pattern.window
#print axioms Voronoi.Flip.Room.angles
#print axioms Voronoi.Flip.Room.caps
#print axioms Voronoi.Flip.View.stable
#print axioms Voronoi.Flip.Visit.stable
#print axioms Voronoi.Flip.along_zero
#print axioms Voronoi.Flip.alt_sq
#print axioms Voronoi.Flip.angle
#print axioms Voronoi.Flip.angles
#print axioms Voronoi.Flip.bands
#print axioms Voronoi.Flip.bits_injective
#print axioms Voronoi.Flip.compare_unit
#print axioms Voronoi.Flip.distinct
#print axioms Voronoi.Flip.durable
#print axioms Voronoi.Flip.edges_card
#print axioms Voronoi.Flip.eventually_room
#print axioms Voronoi.Flip.in_change
#print axioms Voronoi.Flip.in_unit
#print axioms Voronoi.Flip.length_cont
#print axioms Voronoi.Flip.length_one
#print axioms Voronoi.Flip.length_pos
#print axioms Voronoi.Flip.length_sq
#print axioms Voronoi.Flip.length_zero
#print axioms Voronoi.Flip.level
#print axioms Voronoi.Flip.location
#print axioms Voronoi.Flip.measure
#print axioms Voronoi.Flip.miss_cont
#print axioms Voronoi.Flip.patterns
#print axioms Voronoi.Flip.perpendicular
#print axioms Voronoi.Flip.perturb
#print axioms Voronoi.Flip.projected
#print axioms Voronoi.Flip.residual
#print axioms Voronoi.Flip.residual_size
#print axioms Voronoi.Flip.separate
#print axioms Voronoi.Flip.shifted
#print axioms Voronoi.Flip.shifted_new
#print axioms Voronoi.Flip.tan_change
#print axioms Voronoi.Flip.tan_unit
#print axioms Voronoi.Flip.up_size
#print axioms Voronoi.line_voronoi_flip
