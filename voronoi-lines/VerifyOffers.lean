import Voronoi.Offers
import Voronoi.Departure
import Voronoi.Bearings

open scoped Classical in
example :
    ∃ (ε K : ℝ) (m : ℕ) (C : ℝ), 0 < ε ∧ ε ≤ 1/100 ∧ 2 ≤ K ∧ 1 ≤ m ∧ 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ nz : ∀ i : ↥L, Nonempty i.val,
    ∀ Z : ↥L → Finset (EuclideanSpace ℝ (Fin 3)),
    ∀ N : EuclideanSpace ℝ (Fin 3), ‖N‖ = 1 →
    ∀ l u : Fin m → ℝ, (∀ k, 0 < l k) → (∀ k, l k ≤ u k) →
    (∀ ⦃k j⦄, k < j → K*u k ≤ l j) →
    ∀ E : Finset (↥L × ↥L),
    let q := fun (i : ↥L) (X : EuclideanSpace ℝ (Fin 3)) =>
      letI := nz i
      (EuclideanGeometry.orthogonalProjection i.val X : EuclideanSpace ℝ (Fin 3))
    (∀ e ∈ E, e.1 ≠ e.2 ∧ ∃ T : ↥L → EuclideanSpace ℝ (Fin 3),
      (∀ i, i = e.1 ∨ i = e.2 → T i ∈ Z i) ∧
      ∀ k, ∃ X Q : EuclideanSpace ℝ (Fin 3),
      let r := inner ℝ N (X-Q)
      let w := ‖X-Q-r • N‖
      0 < r ∧ w/r ∈ Set.Icc (l k) (u k) ∧ w/r ≤ ε ∧
      (∀ i : ↥L, (∀ j : ↥L, Metric.infDist X (i.val : Set _) ≤ Metric.infDist X (j.val : Set _)) ↔
        i = e.1 ∨ i = e.2) ∧
      ∀ i : ↥L, i = e.1 ∨ i = e.2 → dist (q i X) Q ≤ ε*w ∧ dist (q i X) (T i) ≤ ε*w) →
    (E.card:ℝ) ≤ C * (∑ i, ((Z i).card : ℝ)) * (1 + Real.log (1 + Real.log (L.card:ℝ))) :=
  Voronoi.line_voronoi_offers

#print axioms Voronoi.Farthest.Seen.mono
#print axioms Voronoi.Farthest.farther
#print axioms Voronoi.Farthest.farthest
#print axioms Voronoi.Farthest.next
#print axioms Voronoi.Farthest.Prefix.empty
#print axioms Voronoi.Farthest.Prefix.separated
#print axioms Voronoi.Farthest.Prefix.add
#print axioms Voronoi.Farthest.initial
#print axioms Voronoi.Farthest.priority
#print axioms Voronoi.Departure.Route.flip_others
#print axioms Voronoi.Departure.Route.sub_others
#print axioms Voronoi.Departure.Book.Valid.order_eq
#print axioms Voronoi.Departure.Book.Visit.win
#print axioms Voronoi.Departure.Book.Valid.different
#print axioms Voronoi.Departure.Moving.stop
#print axioms Voronoi.Departure.Moving.gaps
#print axioms Voronoi.Departure.Look.visit
#print axioms Voronoi.Departure.framed
#print axioms Voronoi.Departure.Net.routed
#print axioms Voronoi.Departure.Net.count
#print axioms Voronoi.Offers.private_of_close
#print axioms Voronoi.Offers.place
#print axioms Voronoi.Offers.Place.center
#print axioms Voronoi.Offers.replace
#print axioms Voronoi.Offers.Offered.select
#print axioms Voronoi.Offers.assignment
#print axioms Voronoi.Offers.Matches.inj
#print axioms Voronoi.Offers.Matches.ends
#print axioms Voronoi.Offers.Matches.allow
#print axioms Voronoi.Offers.Matches.see
#print axioms Voronoi.Offers.directed
#print axioms Voronoi.Offers.count
#print axioms Voronoi.Offers.Offered.persist
#print axioms Voronoi.Offers.arbitrary
#print axioms Voronoi.Departure.postprice_le
#print axioms Voronoi.Departure.Net.price_le
#print axioms Voronoi.Offers.fee_bound
#print axioms Voronoi.Offers.bound
#print axioms Voronoi.line_voronoi_offers
#print axioms Voronoi.line_voronoi_departure
#print axioms Voronoi.line_voronoi_bearings
#print axioms Voronoi.line_voronoi_contacts
