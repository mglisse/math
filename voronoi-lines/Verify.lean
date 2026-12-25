import Voronoi.Bounds
import Voronoi.DoubleLogSum
import Voronoi.Ranges
import Voronoi.Rulings
import Voronoi.Radix
import Voronoi.AllIterates
import Voronoi.LogStar
import Voronoi.TwoExp
import Voronoi.SingleExp

/-!
Run `lake build Voronoi.Bounds Voronoi.DoubleLogSum Voronoi.Ranges Voronoi.Rulings Voronoi.Radix Voronoi.AllIterates Voronoi.LogStar Voronoi.TwoExp Voronoi.SingleExp` followed by `lake env lean Verify.lean`.
The examples restate the theorems using Mathlib definitions alone.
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

open scoped Classical in
example : ∀ τ : ℝ, 0 < τ →
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ h : ∀ i : ↥L, Nonempty i.val, ∀ M : Finset (Finset ↥L),
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∃ x : EuclideanSpace ℝ (Fin 3),
      (∀ i : L, i ∈ I ↔ i.val ∈ L ∧ ∀ j ∈ L,
        Metric.infDist x (i.val : Set _) ≤ Metric.infDist x (j : Set _)) ∧
      let q := fun i : ↥L =>
        letI := h i
        (EuclideanGeometry.orthogonalProjection i.val x : EuclideanSpace ℝ (Fin 3))
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        τ * Metric.diam (q '' (I : Set ↥L)) ≤ dist (q i) (q j)) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_separated_contacts h

open scoped Classical in
example : ∀ τ : ℝ, 0 < τ →
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ h : ∀ i : ↥L, Nonempty i.val, ∀ M : Finset (Finset ↥L),
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∃ x : EuclideanSpace ℝ (Fin 3),
      (∀ i : L, i ∈ I ↔ i.val ∈ L ∧ ∀ j ∈ L,
        Metric.infDist x (i.val : Set _) ≤ Metric.infDist x (j : Set _)) ∧
      let q := fun i : ↥L =>
        letI := h i
        (EuclideanGeometry.orthogonalProjection i.val x : EuclideanSpace ℝ (Fin 3))
      ∃ i ∈ I, ∃ j ∈ I,
        τ * Metric.diam (q '' (I : Set ↥L)) ≤ Metric.infDist (q j) (i.val : Set _)) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_distant_contact h

open scoped Classical in
example : ∀ τ : ℝ, 0 < τ →
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ h : ∀ i : ↥L, Nonempty i.val, ∀ a : ℝ, 0 < a → ∀ M : Finset (Finset ↥L),
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∃ x : EuclideanSpace ℝ (Fin 3),
      (∀ i : L, i ∈ I ↔ i.val ∈ L ∧ ∀ j ∈ L,
        Metric.infDist x (i.val : Set _) ≤ Metric.infDist x (j : Set _)) ∧
      let q := fun i : ↥L =>
        letI := h i
        (EuclideanGeometry.orthogonalProjection i.val x : EuclideanSpace ℝ (Fin 3))
      let d := Metric.diam (q '' (I : Set ↥L))
      (∃ i ∈ I, ∃ j ∈ I, τ * a * d ≤ Metric.infDist (q j) (i.val : Set _)) ∧
      ∀ i ∈ I, ∀ j ∈ I, Metric.infDist (q j) (i.val : Set _) ≤ a * d) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_uniform_aspect h

open scoped Classical in
example : ∀ τ : ℝ, 0 < τ → ∀ K : ℝ,
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ h : ∀ i : ↥L, Nonempty i.val,
    ∀ a : ℝ → ℝ, (∀ t > 0, 0 < a t) → MonotoneOn a (Set.Ioi 0) →
    (∀ t > 0, a (2*t) ≤ K * a t) → ∀ M : Finset (Finset ↥L),
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∃ x : EuclideanSpace ℝ (Fin 3),
      (∀ i : L, i ∈ I ↔ i.val ∈ L ∧ ∀ j ∈ L,
        Metric.infDist x (i.val : Set _) ≤ Metric.infDist x (j : Set _)) ∧
      let q := fun i : ↥L =>
        letI := h i
        (EuclideanGeometry.orthogonalProjection i.val x : EuclideanSpace ℝ (Fin 3))
      let d := Metric.diam (q '' (I : Set ↥L))
      ∃ t > 0, d = t * a t ∧
      (∃ i ∈ I, ∃ j ∈ I, τ * a t * d ≤ Metric.infDist (q j) (i.val : Set _)) ∧
      ∀ i ∈ I, ∀ j ∈ I, Metric.infDist (q j) (i.val : Set _) ≤ a t * d) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_scales h

open scoped Classical in
example : ∀ K : ℝ, 2 ≤ K →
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
    let h := fun I : Finset ↥L =>
      ⨆ p : ↥I × ↥I, Metric.infDist (q I p.2.val) (p.1.val.val : Set _)
    (∀ I ∈ M, ∀ I' ∈ M, K*d I ≤ d I' →
      2*h I ≤ h I' ∧ 2*(d I^2/h I) ≤ d I'^2/h I') →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_paths h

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
    let h := fun I : Finset ↥L =>
      ⨆ p : ↥I × ↥I, Metric.infDist (q I p.2.val) (p.1.val.val : Set _)
    (∃ T : ℝ, 0 < T ∧ ∀ I ∈ M, d I ≤ K*T ∧ T*h I ≤ d I^2) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_travel h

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
    let h := fun I : Finset ↥L =>
      ⨆ p : ↥I × ↥I, Metric.infDist (q I p.2.val) (p.1.val.val : Set _)
    (∃ H : ℝ, 0 < H ∧ ∀ I ∈ M, H ≤ h I ∧ h I ≤ 2*H) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  Voronoi.line_voronoi_fixed_width

open scoped Classical in
example : ∀ K : ℝ, 2 ≤ K →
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
    let h := fun I : Finset ↥L =>
      ⨆ p : ↥I × ↥I, Metric.infDist (q I p.2.val) (p.1.val.val : Set _)
    (∀ I ∈ M, ∀ I' ∈ M, K*d I ≤ d I' →
      h I ≤ K*h I' ∧ 2*(d I^2/h I) ≤ d I'^2/h I') →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_plateaus h

open scoped Classical in
example : ∀ K : ℝ, 2 ≤ K →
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
    let h := fun I : Finset ↥L =>
      ⨆ p : ↥I × ↥I, Metric.infDist (q I p.2.val) (p.1.val.val : Set _)
    (∀ I ∈ M, ∀ I' ∈ M, K*d I ≤ d I' →
      h I ≤ K*h I' ∧ d I^2/h I ≤ K*(d I'^2/h I')) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_windows h

open scoped Classical in
example : ∀ K : ℝ, 2 ≤ K →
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
    let h := fun I : Finset ↥L =>
      ⨆ p : ↥I × ↥I, Metric.infDist (q I p.2.val) (p.1.val.val : Set _)
    (∀ I ∈ M, ∀ I' ∈ M, K*d I ≤ d I' → h I' ≤ K*h I) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_falling h

open scoped Classical in
example : ∀ K : ℝ, 2 ≤ K →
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
    let h := fun I : Finset ↥L =>
      ⨆ p : ↥I × ↥I, Metric.infDist (q I p.2.val) (p.1.val.val : Set _)
    (∀ I ∈ M, ∀ I' ∈ M, K*d I ≤ d I' → d I^2/h I ≤ K*(d I'^2/h I')) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_stations h

open scoped Classical in
example : ∀ τ : ℝ, 0 < τ →
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ h : ∀ i : ↥L, Nonempty i.val, ∀ M : Finset (Finset ↥L),
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∃ x : EuclideanSpace ℝ (Fin 3),
      (∀ i : L, i ∈ I ↔ i.val ∈ L ∧ ∀ j ∈ L,
        Metric.infDist x (i.val : Set _) ≤ Metric.infDist x (j : Set _)) ∧
      ∃ s d w : ℝ, 0 < s ∧
      let q := fun i : ↥L =>
        letI := h i
        (EuclideanGeometry.orthogonalProjection i.val x : EuclideanSpace ℝ (Fin 3))
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        (∃ u ∈ i.val.direction, ∃ v ∈ j.val.direction, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
          min ‖u-v‖ ‖u+v‖ ∈ Set.Icc (τ*s) s) ∧
        dist (q i) (q j) ∈ Set.Icc (τ*d) d ∧
        max (dist (q i) (q j)) (Metric.infDist (q j) (i.val : Set _)/s) ∈ Set.Icc (τ*w) w) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_relative_separation h

open scoped Classical in
example : ∀ τ : ℝ, 0 < τ →
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ h : ∀ i : ↥L, Nonempty i.val, ∀ M : Finset (Finset ↥L),
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∃ x : EuclideanSpace ℝ (Fin 3),
      (∀ i : L, i ∈ I ↔ i.val ∈ L ∧ ∀ j ∈ L,
        Metric.infDist x (i.val : Set _) ≤ Metric.infDist x (j : Set _)) ∧
      ∃ s : ℝ, 0 < s ∧ ∃ a ∈ I, ∃ b ∈ I,
      let q := fun i : ↥L =>
        letI := h i
        (EuclideanGeometry.orthogonalProjection i.val x : EuclideanSpace ℝ (Fin 3))
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        (∃ u ∈ i.val.direction, ∃ v ∈ j.val.direction, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
          min ‖u-v‖ ‖u+v‖ ∈ Set.Icc (τ*s) s) ∧
        τ * Metric.infDist (q j) (i.val : Set _) ≤ s * dist (q a) (q b)) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_thin_contacts h

open scoped Classical in
example : ∀ τ : ℝ, 0 < τ →
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ h : ∀ i : ↥L, Nonempty i.val, ∀ w : ↥L → ↥L → ℝ, ∀ M : Finset (Finset ↥L),
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∃ x : EuclideanSpace ℝ (Fin 3),
      (∀ i : L, i ∈ I ↔ i.val ∈ L ∧ ∀ j ∈ L,
        Metric.infDist x (i.val : Set _) ≤ Metric.infDist x (j : Set _)) ∧
      ∃ s W : ℝ, 0 < s ∧
      let q := fun i : ↥L =>
        letI := h i
        (EuclideanGeometry.orthogonalProjection i.val x : EuclideanSpace ℝ (Fin 3))
      let d := Metric.diam (q '' (I : Set ↥L))
      let t := fun i j : ↥L => Metric.infDist (q j) (i.val : Set _) / s
      (∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ τ * W ≤ max d (t i j)) ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        (∃ u ∈ i.val.direction, ∃ v ∈ j.val.direction, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
          min ‖u-v‖ ‖u+v‖ ∈ Set.Icc (τ*s) s) ∧
        t i j ≤ W ∧ (τ * W ≤ max d (t i j) ∨ (τ * W ≤ w i j ∧ τ * w i j ≤ W))) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_pair_scales h

open scoped Classical in
example : ∀ τ : ℝ, 0 < τ →
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ M : Finset (Finset ↥L),
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∃ x : EuclideanSpace ℝ (Fin 3),
      (∀ i : L, i ∈ I ↔ i.val ∈ L ∧ ∀ j ∈ L,
        Metric.infDist x (i.val : Set _) ≤ Metric.infDist x (j : Set _)) ∧
      ∃ i ∈ I, ∃ j ∈ I, ∃ u ∈ i.val.direction, ∃ v ∈ j.val.direction,
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ |inner ℝ u v| ≤ 1-τ) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_direction_gap h

open scoped Classical in
example :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ R : ℝ, 0 < R → ∀ M : Finset (Finset ↥L),
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∃ x : EuclideanSpace ℝ (Fin 3),
      (∀ i : L, i ∈ I ↔ i.val ∈ L ∧ ∀ j ∈ L,
        Metric.infDist x (i.val : Set _) ≤ Metric.infDist x (j : Set _)) ∧
      ∀ i ∈ I, Metric.infDist x (i.val : Set (EuclideanSpace ℝ (Fin 3))) ∈ Set.Icc R (2*R)) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  Voronoi.line_voronoi_radius_band

open scoped Classical in
example : ∀ K : ℝ, 2 ≤ K →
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
    let h := fun I : Finset ↥L =>
      ⨆ p : ↥I × ↥I, Metric.infDist (q I p.2.val) (p.1.val.val : Set _)
    (∀ I ∈ M, ∀ I' ∈ M, K*d I ≤ d I' →
      Metric.diam ((q I '' (I : Set ↥L)) ∪ (q I' '' (I' : Set ↥L))) ≤ 1024*d I' →
      d I^2/h I ≤ K*(d I'^2/h I')) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_local h

open scoped Classical in
example :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ M : Finset (Finset ↥L), ∀ p : Finset ↥L → ℕ,
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∃ x : EuclideanSpace ℝ (Fin 3),
      (∀ i : L, i ∈ I ↔ i.val ∈ L ∧ ∀ j ∈ L,
        Metric.infDist x (i.val : Set _) ≤ Metric.infDist x (j : Set _)) ∧
      ∃ i ∈ I, ∃ j ∈ I, ∃ u ∈ i.val.direction, ∃ v ∈ j.val.direction,
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ∀ J ∈ I.powersetCard 2,
          1 ≤ (2:ℝ)^(2^(p J) : ℕ)*min ‖u-v‖ ‖u+v‖) →
    (M.card : ℝ) ≤ C * ((∑ J ∈ M.biUnion (fun I => I.powersetCard 2), (p J+3):ℕ):ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  Voronoi.line_voronoi_precision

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
    let h := fun I : Finset ↥L =>
      ⨆ p : ↥I × ↥I, Metric.infDist (q I p.2.val) (p.1.val.val : Set _)
    (∃ A : ℝ, 0 ≤ A ∧ ∀ I ∈ M, A*d I ≤ d I^2/h I ∧ d I^2/h I ≤ 2*A^2*d I) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  Voronoi.line_voronoi_square

example :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ q : ℕ, (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise (fun i j =>
      ∀ u ∈ i.direction, ∀ v ∈ j.direction, ‖u‖ = 1 → ‖v‖ = 1 →
        u ≠ v → 1 ≤ (2:ℝ)^(2^q : ℕ)*‖u-v‖) →
    let nearest (x : EuclideanSpace ℝ (Fin 3)) :=
      {i | i ∈ L ∧ ∀ j ∈ L, Metric.infDist x (i : Set _) ≤ Metric.infDist x (j : Set _)}
    let diagram : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
      {S | ∃ x, S = connectedComponentIn {y | nearest y = nearest x} x}
    diagram.Finite ∧ (diagram.ncard:ℝ) ≤
      C * (q+4:ℝ) * (L.card:ℝ)^2 * (1+Real.log (1+Real.log (L.card:ℝ)))^k :=
  Voronoi.line_voronoi_directions

example :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ d m : ℕ, (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise (fun i j =>
      ∀ u ∈ i.direction, ∀ v ∈ j.direction, ‖u‖ = 1 → ‖v‖ = 1 →
        u ≠ v → 1 ≤ (L.card:ℝ)^(d*(Nat.log 2 L.card+1)^m)*‖u-v‖) →
    let nearest (x : EuclideanSpace ℝ (Fin 3)) :=
      {i | i ∈ L ∧ ∀ j ∈ L, Metric.infDist x (i : Set _) ≤ Metric.infDist x (j : Set _)}
    let diagram : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
      {S | ∃ x, S = connectedComponentIn {y | nearest y = nearest x} x}
    diagram.Finite ∧ (diagram.ncard:ℝ) ≤
      C * (d+m+5:ℝ) * (L.card:ℝ)^2 * (1+Real.log (1+Real.log (L.card:ℝ)))^k :=
  Voronoi.line_voronoi_polylog_bits

example :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ q : ℕ, (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise (fun i j =>
      ∀ u ∈ i.direction, ∀ v ∈ j.direction, ‖u‖ = 1 → ‖v‖ = 1 →
        u ≠ v → 1 ≤ (2:ℝ)^(2^q : ℕ)*‖u-v‖) →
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
      C * (q+4:ℝ) * (L.card:ℝ)^2 * (1+Real.log (1+Real.log (L.card:ℝ)))^k :=
  Voronoi.line_voronoi_directions_total

example :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ d m : ℕ, (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise (fun i j =>
      ∀ u ∈ i.direction, ∀ v ∈ j.direction, ‖u‖ = 1 → ‖v‖ = 1 →
        u ≠ v → 1 ≤ (L.card:ℝ)^(d*(Nat.log 2 L.card+1)^m)*‖u-v‖) →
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
      C * (d+m+5:ℝ) * (L.card:ℝ)^2 * (1+Real.log (1+Real.log (L.card:ℝ)))^k :=
  Voronoi.line_voronoi_polylog_bits_total

open scoped Classical in
example : ∀ K : ℝ, 2 ≤ K →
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
    let h := fun I : Finset ↥L =>
      ⨆ p : ↥I × ↥I, Metric.infDist (q I p.2.val) (p.1.val.val : Set _)
    let t := fun I => d I^2/h I
    let close := fun I J : Finset ↥L =>
      Metric.diam ((q I '' (I : Set ↥L)) ∪ (q J '' (J : Set ↥L))) ≤ 1024*d J
    let fork := fun I J W : Finset ↥L =>
      K*d I < d J ∧ d J < d W ∧ K*t J < d W ∧ K*t W < t I ∧
        close I J ∧ close J W ∧ close I W
    ∀ c : Finset ↥L → ℕ,
    (∀ I ∈ M, ∀ J ∈ M, ∀ W ∈ M, fork I J W → c I = c J → c I ≠ c W) →
    (M.card : ℝ) ≤ C *
      ((∑ e ∈ M.biUnion (fun I => I.powersetCard 2),
        ((M.filter fun I => e ⊆ I).image c).card : ℕ) : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_fork_colors h

open scoped Classical in
example : ∀ K : ℝ, 2 ≤ K →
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
    let h := fun I : Finset ↥L =>
      ⨆ p : ↥I × ↥I, Metric.infDist (q I p.2.val) (p.1.val.val : Set _)
    let t := fun I => d I^2/h I
    let close := fun I J : Finset ↥L =>
      Metric.diam ((q I '' (I : Set ↥L)) ∪ (q J '' (J : Set ↥L))) ≤ 1024*d J
    let fork := fun I J W : Finset ↥L =>
      K*d I < d J ∧ d J < d W ∧ K*t J < d W ∧ K*t W < t I ∧
        close I J ∧ close J W ∧ close I W
    ∀ m : ℕ, (¬ ∃ f : List Bool → Finset ↥L,
      (∀ w : List Bool, w.length ≤ m → f w ∈ M) ∧
      ∀ w : List Bool, w.length < m →
        fork (f w) (f (w ++ [false])) (f (w ++ [true]))) →
    (M.card : ℝ) ≤ C * m * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  fun _ h => Voronoi.line_voronoi_forks h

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
        C * (L.card:ℝ)^2 * (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  Voronoi.line_voronoi_double_log_sum

example : ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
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
    let l (j : ℕ) := (fun x : ℝ => 1 + Real.logb 2 x)^[j] (max 2 (L.card:ℝ))
    diagram.Finite ∧ memberships.Finite ∧ incidences.Finite ∧
      (diagram.ncard : ℝ) + memberships.ncard + incidences.ncard ≤
        C * (L.card:ℝ)^2 * (l 2)^2 * l r :=
  Voronoi.line_voronoi_iterated_sum

#check Voronoi.line_voronoi_iterated_sum
#print axioms Voronoi.line_voronoi_iterated_sum

example : ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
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
    let l (j : ℕ) := (fun x : ℝ => 1 + Real.logb 2 x)^[j] (max 2 (L.card:ℝ))
    diagram.Finite ∧ memberships.Finite ∧ incidences.Finite ∧
      (diagram.ncard : ℝ) + memberships.ncard + incidences.ncard ≤
        C * (L.card:ℝ)^2 * l 2 * l r :=
  Voronoi.line_voronoi_rulings_sum

#check Voronoi.line_voronoi_rulings_sum
#print axioms Voronoi.line_voronoi_rulings_sum

example : ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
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
    let l (j : ℕ) := (fun x : ℝ => 1 + Real.logb 2 x)^[j] (max 2 (L.card:ℝ))
    diagram.Finite ∧ memberships.Finite ∧ incidences.Finite ∧
      (diagram.ncard : ℝ) + memberships.ncard + incidences.ncard ≤
        C * (L.card:ℝ)^2 * l 2 * l r / l 3 :=
  Voronoi.line_voronoi_radix_sum

#check Voronoi.line_voronoi_radix_sum
#print axioms Voronoi.line_voronoi_radix_sum

example : ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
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
    let l (j : ℕ) := (fun x : ℝ => 1 + Real.logb 2 x)^[j] (max 2 (L.card:ℝ))
    diagram.Finite ∧ memberships.Finite ∧ incidences.Finite ∧
      (diagram.ncard : ℝ) + memberships.ncard + incidences.ncard ≤
        C * (L.card:ℝ)^2 * l r :=
  Voronoi.line_voronoi_all_iterates

#check Voronoi.line_voronoi_all_iterates
#print axioms Voronoi.line_voronoi_all_iterates

example : ∃ C : ℕ,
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
    let s := sInf {j : ℕ | L.card ≤ hyperoperation 4 2 j}
    diagram.Finite ∧ memberships.Finite ∧ incidences.Finite ∧
      diagram.ncard + memberships.ncard + incidences.ncard ≤
        L.card^2 * 2^2^2^(C*(s+1)) :=
  Voronoi.line_voronoi_log_star

#check Voronoi.line_voronoi_log_star
#print axioms Voronoi.line_voronoi_log_star

example : ∃ C : ℕ,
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
    let s := sInf {j : ℕ | L.card ≤ hyperoperation 4 2 j}
    diagram.Finite ∧ memberships.Finite ∧ incidences.Finite ∧
      diagram.ncard + memberships.ncard + incidences.ncard ≤
        L.card^2 * 2^2^((s+2)^C) :=
  Voronoi.line_voronoi_two_exp

#check Voronoi.line_voronoi_two_exp
#print axioms Voronoi.line_voronoi_two_exp

example : ∃ C : ℕ,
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
    let s := sInf {j : ℕ | L.card ≤ hyperoperation 4 2 j}
    diagram.Finite ∧ memberships.Finite ∧ incidences.Finite ∧
      diagram.ncard + memberships.ncard + incidences.ncard ≤
        L.card^2 * 2^((s+2)^C) :=
  Voronoi.line_voronoi_single_exp

#check Voronoi.line_voronoi_single_exp
#print axioms Voronoi.line_voronoi_single_exp

#check Voronoi.line_voronoi_double_log_sum
#print axioms Voronoi.line_voronoi_double_log_sum

#check Voronoi.line_voronoi_local
#print axioms Voronoi.line_voronoi_local
#print axioms Voronoi.Local.Tree.skip
#print axioms Voronoi.Local.Offers.ordering
#print axioms Voronoi.Local.Offers.report
#print axioms Voronoi.Local.Layout.zones
#print axioms Voronoi.Local.Layout.tasks
#print axioms Voronoi.Local.ready
#print axioms Voronoi.Local.Cells.pressure
#print axioms Voronoi.Local.placed
#print axioms Voronoi.Local.bound

#check Voronoi.line_voronoi_fork_colors
#print axioms Voronoi.line_voronoi_fork_colors
#check Voronoi.line_voronoi_forks
#print axioms Voronoi.line_voronoi_forks
#print axioms Voronoi.Local.Tree.skip_six
#print axioms Voronoi.Local.estimate
#print axioms Voronoi.Forks.colors
#print axioms Voronoi.Forks.Deep.words
#print axioms Voronoi.Forks.proper
#print axioms Voronoi.Forks.count
#print axioms Voronoi.Forks.charges
#print axioms Voronoi.Forks.below
#print axioms Voronoi.Forks.Below.trans
#print axioms Voronoi.Forks.Below.apart
#print axioms Voronoi.Forks.lower
#print axioms Voronoi.Forks.children
#print axioms Voronoi.Forks.fresh
#print axioms Voronoi.Forks.returning
#print axioms Voronoi.Forks.large_radius
#print axioms Voronoi.Forks.short
#check Voronoi.line_voronoi_directions_total
#print axioms Voronoi.line_voronoi_directions_total
#check Voronoi.line_voronoi_polylog_bits_total
#print axioms Voronoi.line_voronoi_polylog_bits_total
#print axioms Voronoi.Endpoint.paired_of_unique
#print axioms Voronoi.ContactOrder.Scene.pick_rows
#print axioms Voronoi.ContactOrder.Scene.no_opposite
#print axioms Voronoi.ContactOrder.Street.order
#print axioms Voronoi.ContactOrder.weak_tests
#print axioms Voronoi.Bundle.face_checks
#print axioms Voronoi.Stations.Dominant.positive
#print axioms Voronoi.Precision.restricted
#print axioms Voronoi.Germ.local_transfer
#print axioms Voronoi.Precision.all_counts
#check Voronoi.line_voronoi_precision
#print axioms Voronoi.line_voronoi_precision
#check Voronoi.line_voronoi_square
#print axioms Voronoi.line_voronoi_square
#check Voronoi.line_voronoi_directions
#print axioms Voronoi.line_voronoi_directions
#check Voronoi.line_voronoi_polylog_bits
#print axioms Voronoi.line_voronoi_polylog_bits
#print axioms Voronoi.Precision.jumps
#print axioms Voronoi.Precision.bound
#print axioms Voronoi.Precision.charged_or
#print axioms Voronoi.Precision.aspect
#print axioms Voronoi.Precision.parallel
#print axioms Voronoi.Precision.rooms
#print axioms Voronoi.Precision.sets
#print axioms Voronoi.Precision.snapshot
#print axioms Voronoi.Precision.nearby
#print axioms Voronoi.Arbitrary.NearCost.triples
#print axioms Voronoi.Arbitrary.NearCost.quartets
#print axioms Voronoi.Levels.distinct_bound
#print axioms Voronoi.Fan.local_reduction

#check Voronoi.line_voronoi_plateaus
#print axioms Voronoi.line_voronoi_plateaus
#print axioms Voronoi.Plateaus.Cross.blocks
#print axioms Voronoi.Plateaus.Cross.mix
#print axioms Voronoi.Plateaus.Kept.borrowers
#print axioms Voronoi.Plateaus.Second.flat
#check Voronoi.line_voronoi_windows
#print axioms Voronoi.line_voronoi_windows
#print axioms Voronoi.Windows.Twin.late
#print axioms Voronoi.Windows.Kept.borrowers
#print axioms Voronoi.Windows.Kept.roots
#print axioms Voronoi.Windows.atRoots
#check Voronoi.line_voronoi_falling
#print axioms Voronoi.line_voronoi_falling
#print axioms Voronoi.Falling.Plan.exception
#print axioms Voronoi.Falling.run
#print axioms Voronoi.Falling.RootTest.one
#print axioms Voronoi.Falling.Groups.budget
#print axioms Voronoi.Falling.Kept.borrowers
#print axioms Voronoi.Falling.Arranged.group
#check Voronoi.line_voronoi_stations
#print axioms Voronoi.line_voronoi_stations
#print axioms Voronoi.Stations.Series.single
#print axioms Voronoi.Stations.Series.transfer
#print axioms Voronoi.Stations.Link.compare
#print axioms Voronoi.Stations.Check.turn
#print axioms Voronoi.Stations.Records.outer
#print axioms Voronoi.Stations.Kept.report
#print axioms Voronoi.Stations.grouped
#print axioms Voronoi.Falling.Arranged.by_pressure
#print axioms Voronoi.Stations.bound
#check Voronoi.line_voronoi_separated_contacts
#print axioms Voronoi.line_voronoi_separated_contacts
#print axioms Voronoi.Chords.count
#print axioms Voronoi.Chords.Tests.mixed
#print axioms Voronoi.Chords.Block.width_comp
#print axioms Voronoi.Chords.escapes
#print axioms Voronoi.Copies.reduce
#check Voronoi.line_voronoi_distant_contact
#print axioms Voronoi.line_voronoi_distant_contact
#print axioms Voronoi.Breadth.begin_course
#print axioms Voronoi.Breadth.pinned
#check Voronoi.line_voronoi_uniform_aspect
#print axioms Voronoi.line_voronoi_uniform_aspect
#print axioms Voronoi.Aspect.obstacle
#print axioms Voronoi.Aspect.Comparison.push
#print axioms Voronoi.Aspect.turns
#check Voronoi.line_voronoi_scales
#print axioms Voronoi.line_voronoi_scales
#print axioms Voronoi.Synchrony.local_test
#print axioms Voronoi.Scales.Point.packing
#print axioms Voronoi.Scales.plan
#print axioms Voronoi.Scales.Criteria.middle
#print axioms Voronoi.Scales.trial
#print axioms Voronoi.Scales.run
#check Voronoi.line_voronoi_paths
#print axioms Voronoi.line_voronoi_paths
#print axioms Voronoi.Paths.grow
#print axioms Voronoi.Paths.Cluster.axes
#print axioms Voronoi.Paths.Room.follow
#print axioms Voronoi.Paths.Plan.outer_rules
#print axioms Voronoi.Paths.Plan.inner_rules
#print axioms Voronoi.Paths.growing
#check Voronoi.line_voronoi_travel
#print axioms Voronoi.line_voronoi_travel
#print axioms Voronoi.Travel.Visit.sign
#print axioms Voronoi.Travel.other
#print axioms Voronoi.Travel.synchronize
#print axioms Voronoi.Travel.trial
#print axioms Voronoi.Travel.Scene.tally
#print axioms Voronoi.Travel.outer
#print axioms Voronoi.Travel.bound
#check Voronoi.line_voronoi_fixed_width
#print axioms Voronoi.line_voronoi_fixed_width
#print axioms Voronoi.FixedWidth.Match.sign
#print axioms Voronoi.FixedWidth.Loan.turn
#print axioms Voronoi.FixedWidth.Data.steps
#print axioms Voronoi.FixedWidth.colors
#print axioms Voronoi.FixedWidth.Report.plan
#print axioms Voronoi.FixedWidth.bound
#print axioms Voronoi.Ribbon.spatial_radius
#check Voronoi.line_voronoi_relative_separation
#print axioms Voronoi.line_voronoi_relative_separation
#check Voronoi.line_voronoi_pair_scales
#print axioms Voronoi.line_voronoi_pair_scales
#check Voronoi.line_voronoi_transverse_spread
#print axioms Voronoi.line_voronoi_transverse_spread
#print axioms Voronoi.Ribbon.graph
#print axioms Voronoi.Ribbon.barrier
#print axioms Voronoi.Ribbon.concat
#check Voronoi.line_voronoi_thin_contacts
#print axioms Voronoi.line_voronoi_thin_contacts
#print axioms Voronoi.Bundle.count
#print axioms Voronoi.Bundle.aligned
#print axioms Voronoi.Bundle.sum_support
#check Voronoi.line_voronoi_direction_gap
#print axioms Voronoi.line_voronoi_direction_gap
#print axioms Voronoi.Guard.one_pair
#print axioms Voronoi.Guard.protect
#print axioms Voronoi.GuardGrid.Network.bound
#print axioms Voronoi.Banded.compose
#check Voronoi.line_voronoi_radius_band
#print axioms Voronoi.line_voronoi_radius_band
#print axioms Voronoi.ContactOrder.one_range
#print axioms Voronoi.ContactOrder.checks
#print axioms Voronoi.Endpoint.paired
#print axioms Voronoi.Endpoint.Growth.cost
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
