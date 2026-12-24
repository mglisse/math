import Voronoi.Special.Transfer
import Voronoi.Guard.Affine

/-!
# A sharper pair bound for mixed families of nearest triples and quartets
-/

namespace Voronoi
open Finset Exponent Exponent.Count Exponent.Nearest
open scoped Classical

/-- Count prescribed exact nearest sets by their distinct pairs.
Each witness can use a common scale, a distant contact, or a test on
the directions of its short chords. Only the last alternative for
a quartet requires a hypothesis on a three-element subset. -/
theorem line_voronoi_mixed_two_exp (K : ℝ) (pK : 1 ≤ K) :
    ∃ C : ℕ,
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
    let h := fun I : Finset ↥L => ⨆ p : ↥I × ↥I, H I p.1.val p.2.val
    (∃ R : ℝ, 0 < R ∧ ∀ I ∈ M,
      (d I ≤ K * R ∧ R * h I ≤ d I ^ 2) ∨ d I ≤ K * h I ∨
      ((∀ i ∈ I, ∀ j ∈ I, i ≠ j →
          d I ≤ K * dist (q I i) (q I j) ∨
          ∃ u ∈ j.val.direction, ∃ v ∈ i.val.direction,
            ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
            ((h I * dist (q I i) (q I j) ≤ K * max (H I i j) (H I j i) * d I ∧
              min ‖u-v‖ ‖u+v‖ * d I ≤ K * max (H I i j) (H I j i)) ∨
             h I ≤ K * min ‖u-v‖ ‖u+v‖ * d I)) ∧
       (I.card = 4 → ∃ z ∈ I, ∀ u ∈ I.erase z, ∀ v ∈ I.erase z,
         ∀ i ∈ I, ∀ j ∈ I, i ≠ j → dist (q I u) (q I v) ≤ K * dist (q I i) (q I j)))) →
    M.card ≤ (M.biUnion fun I => I.powersetCard 2).card *
      2^2^((Towers.logStar L.card+2)^C) := by
  obtain ⟨C,c⟩ := Special.transfer (Special.count pK)
  refine ⟨C,?_⟩
  rintro L ne dim skew nz M X e q d H h ⟨R,p,good⟩
  apply c L ne dim skew M X e
  intro _ n A a sk k pk cap B sub s same
  let S : Sample R3 := ⟨↥L,n,A,sk,k,pk,cap,B,s⟩
  obtain ⟨f,size,_,_,gap⟩ := Flight.coordinates nz X n a sk pk cap same
  change Special.Eligible K S
  refine ⟨R,p,?_⟩
  intro i mi
  have length (x y : ↥L) : ShortPairs.length S i x y = dist (q i x) (q i y) := by
    rw [Clusters.length_dist,f i mi,f i mi]
  have side (x y : ↥L) : ‖ShortPairs.side S i x y‖ = H i x y := by
    have d := gap i mi x y
    rw [Flight.width_eq] at d
    exact d
  have width : Visits.width S i i = h i := by
    apply iSup_congr
    intro w
    exact side _ _
  rcases good i (sub mi) with a|b|⟨law,shape⟩
  · left
    rwa [width,size _ mi]
  · right
    left
    rwa [width,size _ mi]
  right
  right
  constructor
  · intro x l y r g
    unfold Soft.span
    rw [length,size _ mi,side,side,width]
    rcases law x l y r g with big|⟨u,hu,v,hv,un,vn,z⟩
    · exact .inl big
    right
    have eq : Soft.gap S x y = min ‖u-v‖ ‖u+v‖ := by
      change Bundle.gap (A y).u (A x).u = _
      rw [← Bundle.gap_change un vn (A y).unit (A x).unit (Guard.gap_iff a hu hv un vn),
        Bundle.gap,dist_eq_norm,dist_eq_norm,sub_neg_eq_add]
    rw [eq]
    exact z
  intro t
  obtain ⟨z,m,b⟩ := shape t
  refine ⟨z,m,?_⟩
  intro u l v r x mx y my g
  rw [length,length]
  have keep (w) (d : w ∈ @erase S.label S.order.toDecidableEq i z) : w ∈ i.erase z :=
    mem_erase.mpr ((@mem_erase S.label S.order.toDecidableEq w z i).mp d)
  exact b u (keep _ l) v (keep _ r) x mx y my g

end Voronoi
