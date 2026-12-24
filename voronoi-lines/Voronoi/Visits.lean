import Voronoi.Visits.Comparable
import Voronoi.Guard.Affine

/-!
# Transverse widths near each return of a pair of lines
-/

namespace Voronoi
open Finset Exponent Exponent.Count Exponent.Nearest
open scoped Classical

private theorem pair_distinct {α : Type} [LinearOrder α] {e : α × α} {T : Finset α}
    (m : e ∈ two T) : e.1 ≠ e.2 := (mem_two.mp m).2.2.ne

/-- At each spatial point each pair may have its own list of m ranges
of width ratio 2^b. Apply the test to the exact winning sets and to all
their triples containing the pair. The constant and exponent are independent
of both m and b. -/
theorem line_voronoi_visits :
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
    let H := fun (I : Finset ↥L) (i j : ↥L) => Metric.infDist (q I j) (i.val : Set _)
    let h := fun (I T : Finset ↥L) => ⨆ p : ↥T × ↥T, H I p.1.val p.2.val
    ∀ m b : ℕ,
    (∀ x y : ↥L, x ≠ y → ∀ Z : EuclideanSpace ℝ (Fin 3),
      ∃ B : Finset ℝ, B.card ≤ m ∧
        ∀ I ∈ M, ∀ T ⊆ I, x ∈ T → y ∈ T → 3 ≤ T.card →
        (∀ i ∈ I, dist Z (q I i) ≤ 512*d I) →
        ∃ a ∈ B, 0 < a ∧ a ≤ h I T ∧ h I T ≤ 2^b*a) →
    (M.card : ℝ) ≤ C * (((m*(b+1)+1 : ℕ) : ℝ) * (M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  obtain ⟨C,k,p,c⟩ := Visits.price
  refine ⟨C,k,p,?_⟩
  intro L ne dim skew nz M X e q d H h m b law
  apply c L ne dim skew M X e (m*(b+1)+1)
  intro _ n A a sk k pk cap B sub s same
  let S : Sample R3 := ⟨↥L,n,A,sk,k,pk,cap,B,s⟩
  obtain ⟨f,size,_,_,gap⟩ := Flight.coordinates nz X n a sk pk cap same
  have width (i) (mi : i ∈ B) (T : Finset ↥L) : Visits.width S i T = h i T := by
    apply iSup_congr
    intro p
    have d := gap i mi p.1.val p.2.val
    rw [Flight.width_eq] at d
    exact d
  apply Visits.cost (n:=b) (K:=(2:ℝ)^b) _ le_rfl
  intro z Z
  by_cases lt : z.1 ≠ z.2
  · obtain ⟨R,l,r⟩ := law z.1 z.2 lt Z
    refine ⟨R,l,?_⟩
    intro i mi T t y u near
    obtain ⟨x₁,x₂,_⟩ := mem_two.mp y
    rw [width i mi]
    apply r i (sub mi) T t x₁ x₂ u
    intro j mj
    have q₁ : S.Q i j = q i j := f i mi j
    have q₂ : S.d i = d i := size i mi
    rw [← q₁,← q₂]
    exact near _ (Anchors.mem_feet (S:=S) mj)
  exact ⟨∅,by simp,fun _ _ _ _ h => (lt (pair_distinct h)).elim⟩

/-- A sufficient condition needing no list. All pair widths at a
mark are comparable, and variation caused by translating a contact
by one diameter is small compared with the width of that pair. -/
theorem line_voronoi_comparable_widths (K : ℝ) (pK : 1 ≤ K) :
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
    let H := fun (I : Finset ↥L) (i j : ↥L) => Metric.infDist (q I j) (i.val : Set _)
    let h := fun (I T : Finset ↥L) => ⨆ p : ↥T × ↥T, H I p.1.val p.2.val
    (∀ I ∈ M, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      let w := max (H I i j) (H I j i)
      h I I ≤ K*w ∧
      ∃ u ∈ i.val.direction, ∃ v ∈ j.val.direction, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        1024*min ‖u-v‖ ‖u+v‖*d I ≤ w) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  obtain ⟨C,k,p,c⟩ := Flight.transfer (Visits.comparable pK)
  refine ⟨C,k,p,?_⟩
  intro L ne dim skew nz M X e q d H h law
  apply c L ne dim skew M X e
  intro _ n A a sk k pk cap B sub s same
  let S : Sample R3 := ⟨↥L,n,A,sk,k,pk,cap,B,s⟩
  obtain ⟨f,size,_,_,gap⟩ := Flight.coordinates nz X n a sk pk cap same
  have width (i) (mi : i ∈ B) (T : Finset ↥L) : Visits.width S i T = h i T := by
    apply iSup_congr
    intro p
    have d := gap i mi p.1.val p.2.val
    rw [Flight.width_eq] at d
    exact d
  change Visits.Comparable K S
  intro i mi z y
  obtain ⟨x₁,x₂,_⟩ := mem_two.mp y
  obtain ⟨bound,u,hu,v,hv,up,vp,sep⟩ := law i (sub mi) z.1 x₁ z.2 x₂ (pair_distinct y)
  have eq : Visits.pair (S.L z.1) (S.L z.2) (S.X i) = max (H i z.1 z.2) (H i z.2 z.1) := by
    have p := gap i mi z.1 z.2
    have r := gap i mi z.2 z.1
    rw [Flight.width_eq] at p r
    exact congrArg₂ max p r
  dsimp only
  rw [eq,width i mi i]
  refine ⟨bound,?_⟩
  change 1024*Bundle.gap (A z.1).u (A z.2).u*S.d i ≤ _
  rw [size _ mi,← Bundle.gap_change up vp (A _).unit (A _).unit (Guard.gap_iff a hu hv up vp),
    Bundle.gap,dist_eq_norm,dist_eq_norm,sub_neg_eq_add]
  exact sep

end Voronoi
