import Voronoi.Aspect.Count
import Voronoi.Guard.Affine

/-!
# A uniform bound for thin contact sets
-/

namespace Voronoi
open scoped Classical

/-- Count distinct triples and quartets whose transverse width divided by
contact diameter lies between τa and a. The constants are independent of a.
The parameter h supplies the instances for Mathlib's orthogonal projection. -/
theorem line_voronoi_uniform_aspect {τ : ℝ} (pos : 0 < τ) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ h : ∀ i : ↥L, Nonempty i.val, ∀ a : ℝ, 0 < a → ∀ M : Finset (Finset ↥L),
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∃ x : EuclideanSpace ℝ (Fin 3),
      (∀ i : L, i ∈ I ↔ i.val ∈ nearestLines L x) ∧
      let q := fun i : ↥L =>
        letI := h i
        (EuclideanGeometry.orthogonalProjection i.val x : EuclideanSpace ℝ (Fin 3))
      let d := Metric.diam (q '' (I : Set ↥L))
      (∃ i ∈ I, ∃ j ∈ I, τ * a * d ≤ Metric.infDist (q j) (i.val : Set _)) ∧
      ∀ i ∈ I, ∀ j ∈ I, Metric.infDist (q j) (i.val : Set _) ≤ a * d) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  obtain ⟨C,k,p,v⟩ := Aspect.count pos
  refine ⟨2*C,k,by positivity,?_⟩
  intro L ne dim skew nz α pα M t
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
  apply ContactOrder.mix (p:=fun j I => Aspect.Eligible A τ α j I) (fun i l => (t i l).1)
  · intro i l j q
    obtain ⟨X,y,z,w⟩ := (t i l).2
    letI : ∀ i : ↥L, Nonempty i.val := nz
    refine ⟨q,X,fun x => (y x).trans ((Lines.nearest_iff h x).trans
      (Exponent.Nearest.exact_winners A X x)),?_⟩
    let Q := fun j : ↥L =>
      (EuclideanGeometry.orthogonalProjection j.val X : EuclideanSpace ℝ (Fin 3))
    have same : (fun j => (A j).foot X) = Q := funext (fun j => (Lines.projection (h j) X).symm)
    rw [same]
    constructor
    · obtain ⟨a,ha,b,hb,e⟩ := z
      refine ⟨a,ha,b,hb,?_⟩
      rw [← Lines.projection (h b),← Lines.distance (h a)]
      exact e
    intro a ha b hb
    rw [← Lines.projection (h b),← Lines.distance (h a)]
    exact w _ ha _ hb
  intro j u w B sub ht
  have y := v n A sk j u w α pα B ht
  rw [Fintype.card_coe] at y
  have g := (Finset.card_le_card (Exponent.Count.support_mono sub)).trans f
  refine y.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ p.le) d)
  exact_mod_cast g

end Voronoi

