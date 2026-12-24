import Voronoi.Axial

open scoped Classical in
example :
    ∃ (ε K : ℝ) (m C : ℕ), 0 < ε ∧ ε ≤ 1/100 ∧ 2 ≤ K ∧ 1 ≤ m ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => ¬i.Parallel j) →
    ∀ nz : ∀ i : ↥L, Nonempty i.val,
    ∀ N : EuclideanSpace ℝ (Fin 3), ‖N‖ = 1 →
    ∀ l u : Fin m → ℝ, (∀ k, 0 < l k) → (∀ k, l k ≤ u k) →
    (∀ ⦃k j⦄, k < j → K*u k ≤ l j) →
    ∀ E : Finset (↥L × ↥L),
    let q := fun (i : ↥L) (X : EuclideanSpace ℝ (Fin 3)) =>
      letI := nz i
      (EuclideanGeometry.orthogonalProjection i.val X : EuclideanSpace ℝ (Fin 3))
    (∀ e ∈ E, e.1 ≠ e.2 ∧ ∀ k, ∃ X Q : EuclideanSpace ℝ (Fin 3),
      let r := inner ℝ N (X-Q)
      let w := ‖X-Q-r • N‖
      0 < r ∧ w/r ∈ Set.Icc (l k) (u k) ∧ w/r ≤ ε ∧
      (∀ i : ↥L, (∀ j : ↥L, Metric.infDist X (i.val : Set _) ≤ Metric.infDist X (j.val : Set _)) ↔
        i = e.1 ∨ i = e.2) ∧
      (∀ i : ↥L, i = e.1 ∨ i = e.2 → dist (q i X) Q ≤ ε*w) ∧
      ∀ i : ↥L, Metric.infDist Q (i.val : Set _) ≤ ε*w) →
    E.card ≤ C*L.card :=
  Voronoi.line_voronoi_axial

#print axioms Voronoi.line_voronoi_axial
#print axioms Voronoi.Exponent.Angular.Corridor.impossible
#print axioms Voronoi.Exponent.Angular.Aim.match_normal
#print axioms Voronoi.Axial.Pair.shift_error
#print axioms Voronoi.Axial.Pair.score
#print axioms Voronoi.Axial.Pair.tie
#print axioms Voronoi.Axial.Pair.gap_axis
#print axioms Voronoi.Axial.Pair.difference
#print axioms Voronoi.Axial.Pair.lower
#print axioms Voronoi.Axial.Pair.approx
#print axioms Voronoi.Axial.Regular.move
#print axioms Voronoi.Axial.Regular.estimate
#print axioms Voronoi.Axial.Control.at_tie
#print axioms Voronoi.Axial.Control.parallel
#print axioms Voronoi.Axial.Control.acute
#print axioms Voronoi.Axial.Pair.squeeze
#print axioms Voronoi.Axial.Pair.sweep
#print axioms Voronoi.Axial.Box.up
#print axioms Voronoi.Axial.Box.walls
#print axioms Voronoi.Axial.Box.projection
#print axioms Voronoi.Axial.corridor
#print axioms Voronoi.Axial.Pose.chart_move
#print axioms Voronoi.Axial.Arrow.segment
#print axioms Voronoi.Axial.middle_height
#print axioms Voronoi.Axial.Track.blocking
#print axioms Voronoi.Axial.crossing
#print axioms Voronoi.Axial.exists_format
#print axioms Voronoi.Axial.regular
#print axioms Voronoi.Axial.control_cuts
#print axioms Voronoi.Axial.Windows.choose
#print axioms Voronoi.Axial.Contest.impossible
#print axioms Voronoi.Axial.rotate
#print axioms Voronoi.Axial.Tilt.before
#print axioms Voronoi.Axial.make_bundle
#print axioms Voronoi.Axial.Bundle.station
#print axioms Voronoi.Axial.Seen.coords
#print axioms Voronoi.Axial.Match.hit
#print axioms Voronoi.Axial.alternation
#print axioms Voronoi.Axial.ordered_count
#print axioms Voronoi.Axial.edge_count
#print axioms Voronoi.Axial.Graph.exclude
#print axioms Voronoi.Axial.Graph.count
#print axioms Voronoi.Axial.Spot.axis
#print axioms Voronoi.Axial.framed
#print axioms Voronoi.Axial.Mesh.count
