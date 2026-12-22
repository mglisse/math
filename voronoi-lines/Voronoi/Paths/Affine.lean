import Voronoi.Paths.Count
import Voronoi.Guard.Affine

/-!
# Transferring a count with conditions on diameter and transverse width
-/

namespace Voronoi
open scoped Classical

theorem Paths.Rule.estimate (z : Paths.Rule) (v : Guard.Bound (χ:=none) z.applies) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ nz : ∀ i : ↥L, Nonempty i.val,
    ∀ M : Finset (Finset ↥L), ∀ X : Finset ↥L → EuclideanSpace ℝ (Fin 3),
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧
      ∀ i : L, i ∈ I ↔ i.val ∈ nearestLines L (X I)) →
    let q := fun (I : Finset ↥L) (i : ↥L) =>
      letI := nz i
      (EuclideanGeometry.orthogonalProjection i.val (X I) : EuclideanSpace ℝ (Fin 3))
    let d := fun I : Finset ↥L => Metric.diam (q I '' (I : Set ↥L))
    let h := fun I : Finset ↥L =>
      ⨆ p : ↥I × ↥I, Metric.infDist (q I p.2.val) (p.1.val.val : Set _)
    z.ok d h M →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  obtain ⟨C,k,p,v⟩ := z.count v
  refine ⟨2*C,k,by positivity,?_⟩
  intro L ne dim skew nz M X t q diam width law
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
  apply ContactOrder.mix (p:=fun j I => Paths.Eligible A diam width j I) (fun i l => (t i l).1)
  · intro i l j size
    letI : ∀ i : ↥L, Nonempty i.val := nz
    refine ⟨size,X i,fun x => ((t i l).2 x).trans ((Lines.nearest_iff h x).trans
      (Exponent.Nearest.exact_winners A (X i) x)),?_,?_,?_⟩
    · have same : (fun x => (A x).foot (X i)) = q i :=
        funext (fun x => (Lines.projection (h x) (X i)).symm)
      rw [same]
    · have e := Finset.card_pos.mp (by omega : 0 < i.card)
      letI := Finset.nonempty_coe_sort.mpr e
      let g := fun p : ↥i × ↥i => Metric.infDist (q i p.2.val) (p.1.val.val : Set _)
      obtain ⟨⟨x,y⟩,m⟩ := Finite.exists_max g
      refine ⟨x.val,x.property,y.val,y.property,?_⟩
      rw [← Lines.projection (h y.val),← Lines.distance (h x.val)]
      exact ciSup_le m
    intro x hx y hy
    rw [← Lines.projection (h y),← Lines.distance (h x)]
    let g := fun p : ↥i × ↥i => Metric.infDist (q i p.2.val) (p.1.val.val : Set _)
    exact le_ciSup (Set.finite_range g).bddAbove (⟨x,hx⟩,⟨y,hy⟩)
  intro j u w B sub ht
  have y := v n A sk j u w diam width B ht (z.sub law sub)
  rw [Fintype.card_coe] at y
  have g := (Finset.card_le_card (Exponent.Count.support_mono sub)).trans f
  refine y.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ p.le) d)
  exact_mod_cast g

end Voronoi
