import Voronoi.Tilted.Count
import Voronoi.Guard.Affine

/-!
# A width or a direction gap on the short chord of each triple
-/

namespace Voronoi
open Finset Exponent Exponent.Count Exponent.Nearest
open scoped Classical

/-- If the short chord fails the width test, it suffices that its
direction gap is at least (h/(2*d))^k. There is no lower bound on
the actual length of that chord. -/
theorem line_voronoi_triple_angles :
    ∃ (C : ℝ) (j : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ nz : ∀ i : ↥L, Nonempty i.val,
    ∀ M : Finset (Finset ↥L), ∀ X : Finset ↥L → EuclideanSpace ℝ (Fin 3),
    (∀ I ∈ M, I.card = 3 ∧
      ∀ i : L, i ∈ I ↔ i.val ∈ nearestLines L (X I)) →
    let q := fun (I : Finset ↥L) (i : ↥L) =>
      letI := nz i
      (EuclideanGeometry.orthogonalProjection i.val (X I) : EuclideanSpace ℝ (Fin 3))
    let d := fun I : Finset ↥L => Metric.diam (q I '' (I : Set ↥L))
    let H := fun (I : Finset ↥L) (i j : ↥L) => Metric.infDist (q I j) (i.val : Set _)
    let W := fun (I : Finset ↥L) (i j : ↥L) => max (H I i j) (H I j i)
    let h := fun I : Finset ↥L => ⨆ p : ↥I × ↥I, H I p.1.val p.2.val
    ∀ k : ℕ, 1 ≤ k → (∀ I ∈ M, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      2 * dist (q I i) (q I j) < d I →
      d I ≤ (2*d I/h I)^k * W I i j ∨
      ∃ u ∈ i.val.direction, ∃ v ∈ j.val.direction, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        1 ≤ (2*d I/h I)^k * min ‖u-v‖ ‖u+v‖) →
    (M.card : ℝ) ≤ C * (((Nat.log 2 (2*k+105)+4 : ℕ) : ℝ) * (M.biUnion fun I => I.powersetCard 2).card) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^j := by
  obtain ⟨C,j,p,c⟩ := Flight.transfer_factor (G:=Tilted.Cost) Tilted.count
  refine ⟨C,j,p,?_⟩
  intro L ne dim skew nz M X e q d H W h k kpos law
  apply c L ne dim skew M X (fun I mi => ⟨.inl (e I mi).1,(e I mi).2⟩) (Nat.log 2 (2*k+105)+4)
  intro _ n A a sk l pl cap B sub s same
  let S : Sample R3 := ⟨↥L,n,A,sk,l,pl,cap,B,s⟩
  obtain ⟨f,size,_,_,gap⟩ := Flight.coordinates nz X n a sk pl cap same
  refine ⟨k,kpos,rfl,?_⟩
  intro i mi
  refine ⟨(e i (sub mi)).1,?_⟩
  intro x y g small
  have side (x y : ↥L) : ‖ShortPairs.side S i x y‖ = H i x y := by
    have r := gap i mi x y
    rw [Flight.width_eq] at r
    exact r
  have value : Visits.width S i i = h i := by
    apply iSup_congr
    intro w
    exact side _ _
  change Powers.ShortAt S i x y at small
  rw [Powers.ShortAt,Clusters.length_dist,f i mi,f i mi,size i mi] at small
  rcases law i (sub mi) x g.left y g.right g.ne small with z|⟨u,hu,v,hv,un,vn,z⟩
  · left
    rw [Powers.width,side,side,value,size i mi]
    exact z
  right
  have eq : Bundle.gap (S.L x).u (S.L y).u = min ‖u-v‖ ‖u+v‖ := by
    change Bundle.gap (A x).u (A y).u = _
    rw [← Bundle.gap_change un vn (A x).unit (A y).unit (Guard.gap_iff a hu hv un vn),
      Bundle.gap,dist_eq_norm,dist_eq_norm,sub_neg_eq_add]
  rw [Tilted.Open,eq,value,size i mi]
  exact z

end Voronoi
