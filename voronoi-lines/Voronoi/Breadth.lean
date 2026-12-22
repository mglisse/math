import Voronoi.Breadth.Count
import Voronoi.Guard.Affine

/-!
# One contact far from another winning line
-/

namespace Voronoi
open scoped Classical

/-- Count distinct triples and quartets with one distant contact.
The parameter h supplies the instances for Mathlib's orthogonal projection. -/
theorem line_voronoi_distant_contact {τ : ℝ} (pos : 0 < τ) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ h : ∀ i : ↥L, Nonempty i.val, ∀ M : Finset (Finset ↥L),
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∃ x : EuclideanSpace ℝ (Fin 3),
      (∀ i : L, i ∈ I ↔ i.val ∈ nearestLines L x) ∧
      let q := fun i : ↥L =>
        letI := h i
        (EuclideanGeometry.orthogonalProjection i.val x : EuclideanSpace ℝ (Fin 3))
      ∃ i ∈ I, ∃ j ∈ I,
        τ * Metric.diam (q '' (I : Set ↥L)) ≤ Metric.infDist (q j) (i.val : Set _)) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  obtain ⟨C,k,p,v⟩ := Breadth.count pos
  refine ⟨2*C,k,by positivity,?_⟩
  intro L ne dim skew nz M t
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
  apply ContactOrder.mix (p:=fun j I => Breadth.Eligible A τ j I) (fun i l => (t i l).1)
  · intro i l j q
    obtain ⟨X,y,z⟩ := (t i l).2
    letI : ∀ i : ↥L, Nonempty i.val := nz
    refine ⟨q,X,fun x => (y x).trans ((Lines.nearest_iff h x).trans
      (Exponent.Nearest.exact_winners A X x)),?_⟩
    obtain ⟨a,ha,b,hb,e⟩ := z
    refine ⟨a,ha,b,hb,?_⟩
    intro s hs t ht
    let Q := fun j : ↥L =>
      (EuclideanGeometry.orthogonalProjection j.val X : EuclideanSpace ℝ (Fin 3))
    have v := Metric.dist_le_diam_of_mem (i.finite_toSet.image Q).isBounded
      (show Q s ∈ Q '' (i : Set ↥L) from ⟨s,hs,rfl⟩)
      (show Q t ∈ Q '' (i : Set ↥L) from ⟨t,ht,rfl⟩)
    rw [← Lines.projection (h b),← Lines.projection (h s),← Lines.projection (h t),
      ← Lines.distance (h a)]
    exact (mul_le_mul_of_nonneg_left v pos.le).trans e
  intro j u w B sub ht
  have y := v n A sk j u w B ht
  rw [Fintype.card_coe] at y
  have g := (Finset.card_le_card (Exponent.Count.support_mono sub)).trans f
  refine y.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ p.le) d)
  exact_mod_cast g

end Voronoi
