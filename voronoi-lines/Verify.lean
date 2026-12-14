import Voronoi.Bounds

/-!
Run `lake build Voronoi.Bounds` followed by `lake env lean Verify.lean`.
The eleven examples restate the theorems using Mathlib definitions alone.
The proofs use definitional equality, so this tests what is being counted.
-/

example : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    let nearest (x : EuclideanSpace ℝ (Fin 3)) :=
      {i | i ∈ L ∧ ∀ j ∈ L, Metric.infDist x (i : Set _) ≤ Metric.infDist x (j : Set _)}
    let diagram : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
      {S | ∃ x, S = connectedComponentIn {y | nearest y = nearest x} x}
    diagram.Finite ∧ (diagram.ncard : ℝ) ≤ C * (L.card : ℝ) ^ ((2 : ℝ) + ε) :=
  fun _ h => Voronoi.line_voronoi_upper h

example : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    let nearest (x : EuclideanSpace ℝ (Fin 3)) :=
      {i | i ∈ L ∧ ∀ j ∈ L, Metric.infDist x (i : Set _) ≤ Metric.infDist x (j : Set _)}
    let diagram : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
      {S | ∃ x, S = connectedComponentIn {y | nearest y = nearest x} x}
    let memberships : Set (Set (EuclideanSpace ℝ (Fin 3)) × AffineSubspace ℝ _) :=
      {p | p.1 ∈ diagram ∧ ∃ x ∈ p.1, p.2 ∈ nearest x}
    let incidences : Set (Set (EuclideanSpace ℝ (Fin 3)) × Set (EuclideanSpace ℝ (Fin 3))) :=
      {p | p.1 ∈ diagram ∧ p.2 ∈ diagram ∧ ∃ x ∈ p.2, x ∈ closure p.1}
    memberships.Finite ∧ incidences.Finite ∧
      (memberships.ncard : ℝ) + incidences.ncard ≤ C * (L.card : ℝ) ^ ((2 : ℝ) + ε) :=
  fun _ h => Voronoi.line_voronoi_incidences h

example : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    let nearest (x : EuclideanSpace ℝ (Fin 3)) :=
      {i | i ∈ L ∧ ∀ j ∈ L, Metric.infDist x (i : Set _) ≤ Metric.infDist x (j : Set _)}
    let diagram : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
      {S | ∃ x, S = connectedComponentIn {y | nearest y = nearest x} x}
    let memberships : Set (Set (EuclideanSpace ℝ (Fin 3)) × AffineSubspace ℝ _) :=
      {p | p.1 ∈ diagram ∧ ∃ x ∈ p.1, p.2 ∈ nearest x}
    let incidences : Set (Set (EuclideanSpace ℝ (Fin 3)) × Set (EuclideanSpace ℝ (Fin 3))) :=
      {p | p.1 ∈ diagram ∧ p.2 ∈ diagram ∧ ∃ x ∈ p.2, x ∈ closure p.1}
    diagram.Finite ∧ memberships.Finite ∧ incidences.Finite ∧
      (diagram.ncard : ℝ) + memberships.ncard + incidences.ncard ≤
        (L.card:ℝ)^2 * Real.exp (C * (1 + Real.log (L.card:ℝ))^(1-c)) :=
  Voronoi.line_voronoi_rate

example : ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    let nearest (x : EuclideanSpace ℝ (Fin 3)) :=
      {i | i ∈ L ∧ ∀ j ∈ L, Metric.infDist x (i : Set _) ≤ Metric.infDist x (j : Set _)}
    let diagram : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
      {S | ∃ x, S = connectedComponentIn {y | nearest y = nearest x} x}
    let memberships : Set (Set (EuclideanSpace ℝ (Fin 3)) × AffineSubspace ℝ _) :=
      {p | p.1 ∈ diagram ∧ ∃ x ∈ p.1, p.2 ∈ nearest x}
    let incidences : Set (Set (EuclideanSpace ℝ (Fin 3)) × Set (EuclideanSpace ℝ (Fin 3))) :=
      {p | p.1 ∈ diagram ∧ p.2 ∈ diagram ∧ ∃ x ∈ p.2, x ∈ closure p.1}
    diagram.Finite ∧ memberships.Finite ∧ incidences.Finite ∧
      (diagram.ncard : ℝ) + memberships.ncard + incidences.ncard ≤
        C * (L.card:ℝ)^2 * (1 + Real.log (L.card:ℝ))^k :=
  Voronoi.line_voronoi_polylog

example :
    let E := EuclideanSpace ℝ (Fin 3)
    let nearest (L : Finset (AffineSubspace ℝ E)) (x : E) :=
      {i | i ∈ L ∧ ∀ j ∈ L, Metric.infDist x (i : Set E) ≤ Metric.infDist x (j : Set E)}
    let diagram (L : Finset (AffineSubspace ℝ E)) : Set (Set E) :=
      {S | ∃ x, S = connectedComponentIn {y | nearest L y = nearest L x} x}
    let generic (L : Finset (AffineSubspace ℝ E)) :=
      (L : Set (AffineSubspace ℝ E)).Pairwise
        (fun i j => Disjoint (i : Set E) (j : Set E) ∧ ¬ i.Parallel j) ∧
      ∃ h : ∀ i ∈ L, Nonempty (i : AffineSubspace ℝ E),
        ∀ x : E, AffineIndependent ℝ (fun i : nearest L x =>
          letI := h i.val i.property.1
          (EuclideanGeometry.orthogonalProjection i.val x : E))
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (D : ℝ), 1 ≤ D →
    (∀ L : Finset (AffineSubspace ℝ E), L.Nonempty → L.card ≤ n →
      (∀ i ∈ L, Module.finrank ℝ i.direction = 1) → generic L →
      ((diagram L).ncard : ℝ) ≤ D * (L.card : ℝ)^2) →
    ∀ L : Finset (AffineSubspace ℝ E), L.Nonempty → L.card ≤ n →
      (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
      (diagram L).Finite ∧ ((diagram L).ncard : ℝ) ≤ K * D * (L.card : ℝ)^2 :=
  Voronoi.line_voronoi_transfer

example : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    let nearest (x : EuclideanSpace ℝ (Fin 3)) :=
      {i | i ∈ L ∧ ∀ j ∈ L, Metric.infDist x (i : Set _) ≤ Metric.infDist x (j : Set _)}
    let diagram : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
      {S | ∃ x, S = connectedComponentIn {y | nearest y = nearest x} x}
    diagram.Finite ∧ (diagram.ncard : ℝ) ≤ C * (L.card:ℝ)^2 *
      (1+Real.log (L.card:ℝ))^((2:ℝ)+ε) :=
  fun _ h => Voronoi.line_voronoi_log_features h

example : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    let nearest (x : EuclideanSpace ℝ (Fin 3)) :=
      {i | i ∈ L ∧ ∀ j ∈ L, Metric.infDist x (i : Set _) ≤ Metric.infDist x (j : Set _)}
    let diagram : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
      {S | ∃ x, S = connectedComponentIn {y | nearest y = nearest x} x}
    let memberships : Set (Set (EuclideanSpace ℝ (Fin 3)) × AffineSubspace ℝ _) :=
      {p | p.1 ∈ diagram ∧ ∃ x ∈ p.1, p.2 ∈ nearest x}
    let incidences : Set (Set (EuclideanSpace ℝ (Fin 3)) × Set (EuclideanSpace ℝ (Fin 3))) :=
      {p | p.1 ∈ diagram ∧ p.2 ∈ diagram ∧ ∃ x ∈ p.2, x ∈ closure p.1}
    diagram.Finite ∧ memberships.Finite ∧ incidences.Finite ∧
      (diagram.ncard : ℝ) + memberships.ncard + incidences.ncard ≤
        C * (L.card:ℝ)^2 * (1 + Real.log (L.card:ℝ))^((3:ℝ)+ε) :=
  fun _ h => Voronoi.line_voronoi_log_incidences h

example : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    let nearest (x : EuclideanSpace ℝ (Fin 3)) :=
      {i | i ∈ L ∧ ∀ j ∈ L, Metric.infDist x (i : Set _) ≤ Metric.infDist x (j : Set _)}
    let diagram : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
      {S | ∃ x, S = connectedComponentIn {y | nearest y = nearest x} x}
    let memberships : Set (Set (EuclideanSpace ℝ (Fin 3)) × AffineSubspace ℝ _) :=
      {p | p.1 ∈ diagram ∧ ∃ x ∈ p.1, p.2 ∈ nearest x}
    let incidences : Set (Set (EuclideanSpace ℝ (Fin 3)) × Set (EuclideanSpace ℝ (Fin 3))) :=
      {p | p.1 ∈ diagram ∧ p.2 ∈ diagram ∧ ∃ x ∈ p.2, x ∈ closure p.1}
    diagram.Finite ∧ memberships.Finite ∧ incidences.Finite ∧
      (diagram.ncard : ℝ) + memberships.ncard + incidences.ncard ≤
        C * (L.card:ℝ)^2 * (1 + Real.log (L.card:ℝ))^((2:ℝ)+ε) :=
  fun _ h => Voronoi.line_voronoi_log_total h

example : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    let nearest (x : EuclideanSpace ℝ (Fin 3)) :=
      {i | i ∈ L ∧ ∀ j ∈ L, Metric.infDist x (i : Set _) ≤ Metric.infDist x (j : Set _)}
    let diagram : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
      {S | ∃ x, S = connectedComponentIn {y | nearest y = nearest x} x}
    let memberships : Set (Set (EuclideanSpace ℝ (Fin 3)) × AffineSubspace ℝ _) :=
      {p | p.1 ∈ diagram ∧ ∃ x ∈ p.1, p.2 ∈ nearest x}
    let incidences : Set (Set (EuclideanSpace ℝ (Fin 3)) × Set (EuclideanSpace ℝ (Fin 3))) :=
      {p | p.1 ∈ diagram ∧ p.2 ∈ diagram ∧ ∃ x ∈ p.2, x ∈ closure p.1}
    diagram.Finite ∧ memberships.Finite ∧ incidences.Finite ∧
      (diagram.ncard : ℝ) + memberships.ncard + incidences.ncard ≤
        (L.card:ℝ)^2 * (1 + Real.log (L.card:ℝ))^2 *
          Real.exp (C * (1 + Real.log (1 + Real.log (L.card:ℝ)))^(1-c)) :=
  Voronoi.line_voronoi_uniform

example : ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    let nearest (x : EuclideanSpace ℝ (Fin 3)) :=
      {i | i ∈ L ∧ ∀ j ∈ L, Metric.infDist x (i : Set _) ≤ Metric.infDist x (j : Set _)}
    let diagram : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
      {S | ∃ x, S = connectedComponentIn {y | nearest y = nearest x} x}
    let memberships : Set (Set (EuclideanSpace ℝ (Fin 3)) × AffineSubspace ℝ _) :=
      {p | p.1 ∈ diagram ∧ ∃ x ∈ p.1, p.2 ∈ nearest x}
    let incidences : Set (Set (EuclideanSpace ℝ (Fin 3)) × Set (EuclideanSpace ℝ (Fin 3))) :=
      {p | p.1 ∈ diagram ∧ p.2 ∈ diagram ∧ ∃ x ∈ p.2, x ∈ closure p.1}
    diagram.Finite ∧ memberships.Finite ∧ incidences.Finite ∧
      (diagram.ncard : ℝ) + memberships.ncard + incidences.ncard ≤
        C * (L.card:ℝ)^2 * (1 + Real.log (L.card:ℝ))^2 *
          (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  Voronoi.line_voronoi_loglog

example : ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    let nearest (x : EuclideanSpace ℝ (Fin 3)) :=
      {i | i ∈ L ∧ ∀ j ∈ L, Metric.infDist x (i : Set _) ≤ Metric.infDist x (j : Set _)}
    let diagram : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
      {S | ∃ x, S = connectedComponentIn {y | nearest y = nearest x} x}
    let memberships : Set (Set (EuclideanSpace ℝ (Fin 3)) × AffineSubspace ℝ _) :=
      {p | p.1 ∈ diagram ∧ ∃ x ∈ p.1, p.2 ∈ nearest x}
    let incidences : Set (Set (EuclideanSpace ℝ (Fin 3)) × Set (EuclideanSpace ℝ (Fin 3))) :=
      {p | p.1 ∈ diagram ∧ p.2 ∈ diagram ∧ ∃ x ∈ p.2, x ∈ closure p.1}
    diagram.Finite ∧ memberships.Finite ∧ incidences.Finite ∧
      (diagram.ncard : ℝ) + memberships.ncard + incidences.ncard ≤
        C * (L.card:ℝ)^2 * (1 + Real.log (L.card:ℝ)) *
          (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  Voronoi.line_voronoi_single_log

#check Voronoi.line_voronoi_single_log
#print axioms Voronoi.line_voronoi_single_log
#print axioms Voronoi.Anchors.pairs
#print axioms Voronoi.Anchors.tested_budget
#check Voronoi.line_voronoi_loglog
#print axioms Voronoi.line_voronoi_loglog
#print axioms Voronoi.Repetition.price_bound
#print axioms Voronoi.Repetition.estimate
#print axioms Voronoi.Width.one_interval_loglog
#print axioms Voronoi.Width.intervals_loglog
#print axioms Voronoi.Transverse.separated_pairs_loglog
#print axioms Voronoi.Nearby.one_pair_loglog
#check Voronoi.line_voronoi_uniform
#print axioms Voronoi.line_voronoi_uniform
#print axioms Voronoi.Timeline.factor_expo
#check Voronoi.line_voronoi_log_total
#print axioms Voronoi.line_voronoi_log_total
#print axioms Voronoi.Exposure.tested_budget
#check Voronoi.line_voronoi_log_features
#check Voronoi.line_voronoi_log_incidences
#print axioms Voronoi.line_voronoi_log_features
#print axioms Voronoi.line_voronoi_log_incidences
#print axioms Voronoi.Short.budget
#print axioms Voronoi.Width.one_interval
#print axioms Voronoi.Width.intervals
#print axioms Voronoi.Transverse.separated_pairs
#print axioms Voronoi.Nearby.one_pair
#print axioms Voronoi.AngularScale.angles
#print axioms Voronoi.LinearSlice.motion
#print axioms Voronoi.Timeline.estimate
#print axioms Voronoi.Rounding.cliques

#check Voronoi.line_voronoi_transfer
#print axioms Voronoi.line_voronoi_transfer
#print axioms Voronoi.Levels.transfer
#print axioms Voronoi.Fan.reduction
#print axioms Voronoi.Germ.transfer
#check Voronoi.line_voronoi_polylog
#print axioms Voronoi.line_voronoi_polylog
#check Voronoi.line_voronoi_rate
#print axioms Voronoi.line_voronoi_rate
#check Voronoi.line_voronoi_upper
#check Voronoi.line_voronoi_incidences
#print axioms Voronoi.line_voronoi_incidences
#print axioms Voronoi.line_voronoi_upper
#print axioms Voronoi.Exponent.upper
#print axioms Voronoi.Exponent.generic_upper
#print axioms Voronoi.Exponent.exact_support
#print axioms Voronoi.Exponent.generic_dense

#print axioms Voronoi.Arbitrary.transfer
#print axioms Voronoi.Lines.combined_transfer

#print axioms Voronoi.Log.Cut.Overlap.Fit.jump
#print axioms Voronoi.Log.Cut.Overlap.orient
#print axioms Voronoi.Exponent.NearFoot.side_uniform
