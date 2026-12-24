import Voronoi.Departure

open scoped Classical in
example :
    ∃ (ε K : ℝ) (m : ℕ) (C : ℝ), 0 < ε ∧ ε ≤ 1/100 ∧ 2 ≤ K ∧ 1 ≤ m ∧ 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ nz : ∀ i : ↥L, Nonempty i.val,
    ∀ Z : ↥L → EuclideanSpace ℝ (Fin 3),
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
      ∀ i : ↥L, i = e.1 ∨ i = e.2 → dist (q i X) Q ≤ ε*w ∧ dist (q i X) (Z i) ≤ ε*w) →
    (E.card:ℝ) ≤ C * L.card * (1 + Real.log (1 + Real.log (L.card:ℝ))) :=
  Voronoi.line_voronoi_departure

#print axioms Voronoi.line_voronoi_departure
#print axioms Voronoi.Postorder.Gaps.count
#print axioms Voronoi.Departure.Net.bound
#print axioms Voronoi.Departure.Net.price
#print axioms Voronoi.Departure.Net.arbitrary
#print axioms Voronoi.Departure.Across.perturb
#print axioms Voronoi.Departure.straddle
#print axioms Voronoi.Departure.better
#print axioms Voronoi.Departure.Net.count
#print axioms Voronoi.Departure.framed
#print axioms Voronoi.Departure.Look.visit
#print axioms Voronoi.Departure.Look.contact
#print axioms Voronoi.Departure.Book.Valid.count
#print axioms Voronoi.Departure.Book.Valid.ordered
#print axioms Voronoi.Departure.Book.Valid.refs
#print axioms Voronoi.Departure.steps_left
#print axioms Voronoi.Departure.steps_right
#print axioms Voronoi.Departure.Book.Valid.fixed
#print axioms Voronoi.Departure.Book.Valid.path
#print axioms Voronoi.Departure.Book.Valid.view_before
#print axioms Voronoi.Departure.Book.Visit.point
#print axioms Voronoi.Departure.rebase
#print axioms Voronoi.Departure.Book.Contact.coords
#print axioms Voronoi.Departure.both
#print axioms Voronoi.Departure.sides
#print axioms Voronoi.Departure.Steps.side
#print axioms Voronoi.Departure.Steps.count
#print axioms Voronoi.Departure.Moving.count
#print axioms Voronoi.Departure.Moving.gaps
#print axioms Voronoi.Departure.Moving.stop
#print axioms Voronoi.Departure.Alternative.either
#print axioms Voronoi.Departure.Steps.motion
#print axioms Voronoi.Departure.Steps.alternative
#print axioms Voronoi.Departure.Steps.jump
#print axioms Voronoi.Departure.Book.Visit.earlier
#print axioms Voronoi.Departure.Book.Visit.small
#print axioms Voronoi.Departure.Book.Valid.regular
#print axioms Voronoi.Departure.Book.Valid.affine
#print axioms Voronoi.Departure.Book.Valid.turn
#print axioms Voronoi.Departure.conflict
#print axioms Voronoi.Departure.later
#print axioms Voronoi.Departure.Pair.scaled_offset
#print axioms Voronoi.Departure.Book.Valid.sight
#print axioms Voronoi.Departure.along_change
#print axioms Voronoi.Departure.Local.of_travel
#print axioms Voronoi.Departure.short_distance
#print axioms Voronoi.Departure.extrapolate
#print axioms Voronoi.Departure.move_or_short
#print axioms Voronoi.Departure.bracket
#print axioms Voronoi.Departure.Pair.long_chord
#print axioms Voronoi.Departure.Pair.long_offset
#print axioms Voronoi.Departure.Pair.small_tie
#print axioms Voronoi.Departure.Pair.shift
#print axioms Voronoi.Departure.Pair.before
#print axioms Voronoi.Departure.Pair.after
#print axioms Voronoi.Departure.Pair.diff
#print axioms Voronoi.Departure.Pair.actual
#print axioms Voronoi.Departure.Pair.square
#print axioms Voronoi.Departure.Ray.power
#print axioms Voronoi.Departure.Sight.spread
