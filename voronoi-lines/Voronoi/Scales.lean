import Voronoi.Scales.Count
import Voronoi.Guard.Affine

/-!
# A uniform bound with a variable transverse unit
-/

namespace Voronoi
open scoped Classical

/-- Count distinct triples and quartets with one common nondecreasing
scale law. The constants depend only on τ and the doubling factor K.
The parameter h supplies the instances for Mathlib's orthogonal projection. -/
theorem line_voronoi_scales {τ : ℝ} (pos : 0 < τ) (K : ℝ) :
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
      (∀ i : L, i ∈ I ↔ i.val ∈ nearestLines L x) ∧
      let q := fun i : ↥L =>
        letI := h i
        (EuclideanGeometry.orthogonalProjection i.val x : EuclideanSpace ℝ (Fin 3))
      let d := Metric.diam (q '' (I : Set ↥L))
      ∃ t > 0, d = t * a t ∧
      (∃ i ∈ I, ∃ j ∈ I, τ * a t * d ≤ Metric.infDist (q j) (i.val : Set _)) ∧
      ∀ i ∈ I, ∀ j ∈ I, Metric.infDist (q j) (i.val : Set _) ≤ a t * d) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  obtain ⟨C,k,p,v⟩ := Scales.count K pos
  refine ⟨2*C,k,by positivity,?_⟩
  intro L ne dim skew nz α pα mono twice M t
  choose A h using fun i : L => Lines.realization (dim i i.property)
  have sk := ContactOrder.skew h skew
  letI : LinearOrder ↥L := LinearOrder.lift' (Fintype.equivFin ↥L) (Fintype.equivFin ↥L).injective
  have n : 1 ≤ Fintype.card ↥L := by rw [Fintype.card_coe]; exact Finset.card_pos.mpr ne
  have a : 1 ≤ (L.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr ne : 1 ≤ L.card)
  have b := Real.log_nonneg a
  let D := (1 + Real.log (1 + Real.log (L.card:ℝ)))^k
  have d : 0 ≤ D := pow_nonneg (add_nonneg zero_le_one
    (Real.log_nonneg (le_add_of_nonneg_right b))) _
  have f : (Exponent.Count.support M).card ≤ (M.biUnion fun I => I.powersetCard 2).card :=
    (ContactOrder.supported_le M).trans (Finset.card_le_card (by
      intro e a
      simp only [Finset.mem_biUnion] at a ⊢
      exact a))
  rw [mul_assoc (2:ℝ) C,mul_assoc (2:ℝ)]
  apply ContactOrder.mix (p:=fun j I => Scales.Eligible A τ α j I) (fun i l => (t i l).1)
  · intro i l j q
    obtain ⟨X,y,s,r,e,z,w⟩ := (t i l).2
    letI : ∀ i : ↥L, Nonempty i.val := nz
    refine ⟨q,X,fun x => (y x).trans ((Lines.nearest_iff h x).trans
      (Exponent.Nearest.exact_winners A X x)),?_⟩
    let Q := fun j : ↥L =>
      (EuclideanGeometry.orthogonalProjection j.val X : EuclideanSpace ℝ (Fin 3))
    have same : (fun j => (A j).foot X) = Q := funext (fun j => (Lines.projection (h j) X).symm)
    rw [same]
    refine ⟨s,r,e,?_,?_⟩
    · obtain ⟨a,ha,b,hb,e⟩ := z
      refine ⟨a,ha,b,hb,?_⟩
      rw [← Lines.projection (h b),← Lines.distance (h a)]
      exact e
    intro a ha b hb
    rw [← Lines.projection (h b),← Lines.distance (h a)]
    exact w _ ha _ hb
  intro j u w B sub ht
  have law : Scales.Law K α := ⟨fun _ h => pα _ h,
    fun _ _ p h => mono p (p.trans_le h) h,fun _ h => twice _ h⟩
  have y := v n A sk j u w α law B ht
  rw [Fintype.card_coe] at y
  have g := (Finset.card_le_card (Exponent.Count.support_mono sub)).trans f
  refine y.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ p.le) d)
  exact_mod_cast g

end Voronoi
