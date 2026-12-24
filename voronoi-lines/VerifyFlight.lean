import Voronoi.Flight

open scoped Classical in
example : ∀ K : ℝ, 1 ≤ K →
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
    let r := fun (I : Finset ↥L) (i : ↥L) => ‖X I-q I i‖
    let m := fun (I : Finset ↥L) (i : ↥L) => (r I i)⁻¹ • (X I-q I i)
    (∃ T : ℝ, 0 < T ∧ ∀ I ∈ M, d I ≤ K*T ∧ ∀ i ∈ I, ∃ j ∈ I,
      ∀ J ∈ M, i ∈ J → K*r I i ≤ r J i → r I i*‖m I i-m J i‖ ≤ T →
      ‖q J i-q I i‖ ≤ T →
      d I ≤ K*‖q I j-q I i‖ ∧
      (∃ u ∈ j.val.direction, ∃ v ∈ i.val.direction,
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ T*min ‖u-v‖ ‖u+v‖ ≤ K*d I) ∧
      T*Metric.infDist (q I j) (i.val : Set _)*r I i ≤ K*r J i*d I^2) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_flight h

#check Voronoi.line_voronoi_flight
#print axioms Voronoi.line_voronoi_flight
#print axioms Voronoi.Flight.signed_shift
#print axioms Voronoi.Flight.Jump.test
#print axioms Voronoi.Flight.Jump.signed
#print axioms Voronoi.Flight.Jump.distance
#print axioms Voronoi.Flight.Chosen.face
#print axioms Voronoi.Flight.Comparison.turn
#print axioms Voronoi.Flight.Ready.strides
#print axioms Voronoi.Flight.Stable.reduce
#print axioms Voronoi.Flight.bound
#print axioms Voronoi.Flight.transfer
