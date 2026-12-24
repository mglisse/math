import Voronoi.Visits

open scoped Classical in
example :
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
    let h := fun (I T : Finset ↥L) => ⨆ p : ↥T × ↥T, H I p.1.val p.2.val
    ∀ m b : ℕ,
    (∀ x y : ↥L, x ≠ y → ∀ Z : EuclideanSpace ℝ (Fin 3),
      ∃ B : Finset ℝ, B.card ≤ m ∧
        ∀ I ∈ M, ∀ T ⊆ I, x ∈ T → y ∈ T → 3 ≤ T.card →
        (∀ i ∈ I, dist Z (q I i) ≤ 512*d I) →
        ∃ a ∈ B, 0 < a ∧ a ≤ h I T ∧ h I T ≤ 2^b*a) →
    (M.card : ℝ) ≤ C * (((m*(b+1)+1 : ℕ) : ℝ) * (M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  Voronoi.line_voronoi_visits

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
    let h := fun (I T : Finset ↥L) => ⨆ p : ↥T × ↥T, H I p.1.val p.2.val
    (∀ I ∈ M, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      let w := max (H I i j) (H I j i)
      h I I ≤ K*w ∧
      ∃ u ∈ i.val.direction, ∃ v ∈ j.val.direction, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        1024*min ‖u-v‖ ‖u+v‖*d I ≤ w) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  Voronoi.line_voronoi_comparable_widths K pK

#print axioms Voronoi.Flight.transfer_factor
#print axioms Voronoi.Spans.combine
#print axioms Voronoi.Spans.by_color
#print axioms Voronoi.Hulls.count
#print axioms Voronoi.Subsets.count
#print axioms Voronoi.Visits.upper
#print axioms Voronoi.Visits.measured
#print axioms Voronoi.Visits.positive
#print axioms Voronoi.Visits.stable
#print axioms Voronoi.Visits.valid
#print axioms Voronoi.Visits.assigned
#print axioms Voronoi.Visits.index_count
#print axioms Voronoi.Visits.index_mem
#print axioms Voronoi.Visits.listed
#print axioms Voronoi.Visits.cost
#print axioms Voronoi.Visits.uniform
#print axioms Voronoi.Visits.bound
#print axioms Voronoi.Visits.price
#print axioms Voronoi.Visits.shift
#print axioms Voronoi.Visits.change
#print axioms Voronoi.Visits.closer
#print axioms Voronoi.Visits.compare
#print axioms Voronoi.Visits.within
#print axioms Voronoi.Visits.one_range
#print axioms Voronoi.Visits.comparable
#print axioms Voronoi.line_voronoi_visits
#print axioms Voronoi.line_voronoi_comparable_widths
