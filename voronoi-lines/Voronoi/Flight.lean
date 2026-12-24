import Voronoi.Flight.Coordinates

/-!
# Counting using long chords and the ratio of radii
-/

namespace Voronoi
open scoped Classical
open Exponent Exponent.Nearest

/-- For each contact, a single long chord can guarantee a large station change. The
width allowed for that chord increases with the ratio of the two radii. -/
theorem line_voronoi_flight {K : ℝ} (pk : 1 ≤ K) :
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
    let r := fun (I : Finset ↥L) (i : ↥L) => ‖X I-q I i‖
    let m := fun (I : Finset ↥L) (i : ↥L) => (r I i)⁻¹ • (X I-q I i)
    (∃ T : ℝ, 0 < T ∧ ∀ I ∈ M, d I ≤ K*T ∧ ∀ i ∈ I, ∃ j ∈ I,
      ∀ J ∈ M, i ∈ J → K*r I i ≤ r J i → r I i*‖m I i-m J i‖ ≤ T →
      ‖q J i-q I i‖ ≤ T →
      d I ≤ K*‖q I j-q I i‖ ∧
      (∃ u ∈ j.val.direction, ∃ v ∈ i.val.direction,
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ T*min ‖u-v‖ ‖u+v‖ ≤ K*d I) ∧
      T*Metric.infDist (q I j) (i.val : Set _)*r I i ≤ K*r J i*d I^2) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  obtain ⟨C,k,p,h⟩ := Flight.transfer (Flight.bound pk)
  refine ⟨C,k,p,?_⟩
  rintro L ne dim skew nz M X e q d r m ⟨T,pt,w⟩
  apply h L ne dim skew M X e
  intro _ n A a sk k pk cap B sub s same
  let S : Sample R3 := ⟨↥L,n,A,sk,k,pk,cap,B,s⟩
  obtain ⟨f,size,radius,normal,_⟩ :=
    Flight.coordinates nz X n a sk pk cap same
  change Flight.Admits K S
  refine ⟨T,pt,fun i mi => (size _ mi).trans_le (w _ (sub mi)).1,?_⟩
  intro i mi x hx
  obtain ⟨y,hy,g⟩ := (w _ (sub mi)).2 _ hx
  refine ⟨y,hy,?_⟩
  intro j u
  have mj : j ∈ B := u.last
  have b := u.rise
  have l := u.close
  have z := u.span
  rw [radius _ mi _ hx,radius _ mj _ u.hit] at b
  rw [radius _ mi _ hx,normal _ mi _ hx,normal _ mj _ u.hit] at l
  rw [f _ mj,f _ mi] at z
  obtain ⟨big,⟨U,hu,V,hv,un,vn,gap⟩,width⟩ := g _ (sub mj) u.hit b l z
  rw [size _ mi,Flight.width_eq,f _ mi,f _ mi,radius _ mi _ hx,radius _ mj _ u.hit]
  refine ⟨big,?_,?_⟩
  · change T*Bundle.gap (A y).u (A x).u ≤ _
    rw [← Bundle.gap_change un vn (A y).unit (A x).unit (Guard.gap_iff a hu hv un vn),
      Bundle.gap,dist_eq_norm,dist_eq_norm,sub_neg_eq_add]
    exact gap
  change T*‖(A x).residual (q i y)‖*r i x ≤ _
  rw [← Lines.distance (a x)]
  exact width

end Voronoi
