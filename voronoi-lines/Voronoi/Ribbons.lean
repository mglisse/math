import Voronoi.Ribbon.Count
import Voronoi.Guard.Affine

/-!
# Comparable direction gaps and a common transverse scale
-/

namespace Voronoi
open scoped Classical

/-- Along any ordered pair, the witnesses where its transverse separation is
small may use one extra width scale, up to fixed factors. There is no lower
bound on contact separation. The parameter h supplies instances for projection. -/
theorem line_voronoi_pair_scales {τ : ℝ} (pos : 0 < τ) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ h : ∀ i : ↥L, Nonempty i.val, ∀ w : ↥L → ↥L → ℝ, ∀ M : Finset (Finset ↥L),
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∃ x : EuclideanSpace ℝ (Fin 3),
      (∀ i : L, i ∈ I ↔ i.val ∈ nearestLines L x) ∧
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
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  obtain ⟨C,k,p,v⟩ := Ribbon.count pos
  refine ⟨2*C,k,by positivity,?_⟩
  intro L ne dim skew nz scale M t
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
  apply ContactOrder.mix (p:=fun j I => Ribbon.Eligible scale A τ j I) (fun i l => (t i l).1)
  · intro i l j q
    obtain ⟨X,y,s,W,ps,lo,z⟩ := (t i l).2
    letI : ∀ i : ↥L, Nonempty i.val := nz
    let Q := fun j : ↥L =>
      (EuclideanGeometry.orthogonalProjection j.val X : EuclideanSpace ℝ (Fin 3))
    have ne : i.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨r,t⟩,mem,g⟩ := Finset.exists_max_image (i ×ˢ i)
      (fun z => dist (Q z.1) (Q z.2)) (ne.product ne)
    obtain ⟨hr,ht⟩ := Finset.mem_product.mp mem
    have d₀ : Metric.diam (Q '' (i : Set ↥L)) ≤ dist (Q r) (Q t) := by
      refine Metric.diam_le_of_forall_dist_le dist_nonneg ?_
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
      exact g (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩)
    refine ⟨q,X,s,W,fun x => (y x).trans ((Lines.nearest_iff h x).trans
      (Exponent.Nearest.exact_winners A X x)),r,hr,t,ht,ps,?_,?_,?_,?_⟩
    · intro a ha b hb e
      obtain ⟨u,hu,v,hv,up,vp,sep⟩ := (z a ha b hb e).1
      rw [← Bundle.gap_change up vp (A a).unit (A b).unit (Guard.gap_iff h hu hv up vp),
        Bundle.gap,dist_eq_norm,dist_eq_norm,sub_neg_eq_add]
      exact sep
    · intro a ha b hb e
      rw [← Lines.projection (h b),← Lines.distance (h a)]
      exact (z a ha b hb e).2.1
    · obtain ⟨a,ha,b,hb,e,hi⟩ := lo
      refine ⟨a,ha,b,hb,e,?_⟩
      rw [← Lines.projection (h b),← Lines.distance (h a),
        ← Lines.projection (h r),← Lines.projection (h t)]
      exact hi.trans (max_le_max d₀ le_rfl)
    intro a ha b hb e
    rw [← Lines.projection (h b),← Lines.distance (h a),
      ← Lines.projection (h r),← Lines.projection (h t)]
    exact (z a ha b hb e).2.2.imp_left fun u => u.trans (max_le_max d₀ le_rfl)
  intro j u w B sub ht
  have y := v n A sk j u w scale B ht
  rw [Fintype.card_coe] at y
  have g := (Finset.card_le_card (Exponent.Count.support_mono sub)).trans f
  refine y.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ p.le) d)
  exact_mod_cast g

/-- Count distinct triples and quartets of nearest lines. Every pair of
contacts may approach coincidence. At each mark the direction gaps are
comparable. The distances from one contact to another winning line
are comparable after imposing a common lower cutoff equal to the
angle scale times the contact diameter.
The parameter h supplies instances for orthogonal projection. -/
theorem line_voronoi_transverse_spread {τ : ℝ} (pos : 0 < τ) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ h : ∀ i : ↥L, Nonempty i.val, ∀ M : Finset (Finset ↥L),
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∃ x : EuclideanSpace ℝ (Fin 3),
      (∀ i : L, i ∈ I ↔ i.val ∈ nearestLines L x) ∧
      ∃ s W : ℝ, 0 < s ∧ ∃ a ∈ I, ∃ b ∈ I,
      let q := fun i : ↥L =>
        letI := h i
        (EuclideanGeometry.orthogonalProjection i.val x : EuclideanSpace ℝ (Fin 3))
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        (∃ u ∈ i.val.direction, ∃ v ∈ j.val.direction, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
          min ‖u-v‖ ‖u+v‖ ∈ Set.Icc (τ*s) s) ∧
        Metric.infDist (q j) (i.val : Set _) / s ≤ W ∧
        τ * W ≤ max (dist (q a) (q b)) (Metric.infDist (q j) (i.val : Set _) / s)) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  obtain ⟨C,k,p,v⟩ := line_voronoi_pair_scales pos
  refine ⟨C,k,p,?_⟩
  intro L ne dim skew nz M t
  refine v L ne dim skew nz (fun _ _ => 0) M ?_
  intro I m
  obtain ⟨size,X,y,s,W,ps,r,hr,u,hu,z⟩ := t I m
  let Q := fun i : ↥L =>
    letI := nz i
    (EuclideanGeometry.orthogonalProjection i.val X : EuclideanSpace ℝ (Fin 3))
  have b := Metric.dist_le_diam_of_mem (I.finite_toSet.image Q).isBounded
    (show Q r ∈ Q '' (I : Set ↥L) from ⟨r,hr,rfl⟩)
    (show Q u ∈ Q '' (I : Set ↥L) from ⟨u,hu,rfl⟩)
  obtain ⟨i,hi,j,hj,d⟩ := Finset.one_lt_card.mp (show 1 < I.card by omega)
  refine ⟨size,X,y,s,W,ps,⟨i,hi,j,hj,d,((z i hi j hj d).2.2).trans (max_le_max b le_rfl)⟩,?_⟩
  intro a ha c hc e
  have g := z a ha c hc e
  exact ⟨g.1,g.2.1,Or.inl (g.2.2.trans (max_le_max b le_rfl))⟩

end Voronoi

