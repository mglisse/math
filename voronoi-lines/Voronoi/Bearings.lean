import Voronoi.Bearings.Count
import Voronoi.Flight.Coordinates

/-!
# A common angular threshold with only comparisons along the same line
-/

namespace Voronoi
open scoped Classical
open Exponent Exponent.Nearest

/-- Two returns on one line may have different partners. Only returns
turning by widely different amounts toward nearby normals are compared. -/
theorem line_voronoi_bearings :
    ∃ ν : ℝ, 0 < ν ∧ ∀ K : ℝ, 1 ≤ K →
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
    let H := fun (I : Finset ↥L) (i j : ↥L) => Metric.infDist (q I i) (j.val : Set _)
    ∀ A : ℝ, 0 < A →
    (∀ I ∈ M, ∀ i ∈ I, d I ≤ K*(r I i*A) ∧ ∀ j ∈ I, r I i*A*H I i j ≤ K*d I^2) →
    let again := fun (I J : Finset ↥L) (i : ↥L) =>
      i ∈ I ∧ i ∈ J ∧ ∃ x ∈ I, x ∈ J ∧ x ≠ i
    (∀ I ∈ M, ∀ J ∈ M, ∀ U ∈ M, ∀ V ∈ M, ∀ i, again I U i → again J V i →
      let u := dist (m I i) (m U i)
      let v := dist (m J i) (m V i)
      K*A ≤ u → 8*dist (m U i) (m V i) ≤ u → 8*u ≤ v →
      dist (q I i) (q J i) ≤ ν*max (r I i*u) (r J i*v)) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  obtain ⟨ν,pν,b⟩ := Bearings.bound
  refine ⟨ν,pν,?_⟩
  intro K pk
  obtain ⟨C,k,t,h⟩ := Flight.transfer (b K pk)
  refine ⟨C,k,t,?_⟩
  rintro L ne dim skew nz M X e q d r m H A pos small again near
  apply h L ne dim skew M X e
  intro _ n g a sk k pk cap D sub s same
  let S : Sample R3 := ⟨↥L,n,g,sk,k,pk,cap,D,s⟩
  obtain ⟨foot,size,radius,aim,width⟩ := Flight.coordinates nz X n a sk pk cap same
  change Azimuth.Rule (fun Y B => Bearings.Aligned Y B ν) K S
  refine ⟨A,pos,?_,?_,?_⟩
  · intro i mi
    obtain ⟨x,hx⟩ := S.choose_role 0
    have l := (hx _ mi).1
    rw [size _ mi,radius _ mi _ l]
    exact (small _ (sub mi) _ l).1
  · intro i mi x hx y hy
    rw [size _ mi,radius _ mi _ hx,width _ mi]
    exact (small _ (sub mi) _ hx).2 _ hy
  intro i j u v x a₁ a₂
  obtain ⟨y,f,b⟩ := a₁
  obtain ⟨l,c,o⟩ := a₂
  have w : again i u x := ⟨f.left,b.left,y,f.right,b.right,f.ne.symm⟩
  have t : again j v x := ⟨c.left,o.left,l,c.right,o.right,c.ne.symm⟩
  dsimp only
  rw [aim _ f.mem _ f.left,aim _ c.mem _ c.left,aim _ b.mem _ b.left,aim _ o.mem _ o.left,
    radius _ f.mem _ f.left,radius _ c.mem _ c.left,foot _ f.mem,foot _ c.mem]
  exact near _ (sub f.mem) _ (sub c.mem) _ (sub b.mem) _ (sub o.mem) _ w t

/-- In particular each winning contact need only be near its own assigned point.
The point is chosen once per line, and need not lie on it. -/
theorem line_voronoi_contacts (K : ℝ) (pk : 1 ≤ K) :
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
    let H := fun (I : Finset ↥L) (i j : ↥L) => Metric.infDist (q I i) (j.val : Set _)
    ∀ A : ℝ, 0 < A →
    (∀ I ∈ M, ∀ i ∈ I, d I ≤ K*(r I i*A) ∧ ∀ j ∈ I, r I i*A*H I i j ≤ K*d I^2) →
    (∃ Z : ↥L → EuclideanSpace ℝ (Fin 3), ∀ I ∈ M, ∀ i ∈ I,
      dist (q I i) (Z i) ≤ K*(r I i*A)) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  obtain ⟨ν,pos,h⟩ := line_voronoi_bearings
  let B := max K (2*K/ν)
  have low : K ≤ B := le_max_left ..
  have pay : 2*K ≤ B*ν := (div_le_iff₀ pos).mp (le_max_right ..)
  obtain ⟨C,k,t,v⟩ := h B (pk.trans low)
  refine ⟨C,k,t,?_⟩
  rintro L ne dim skew nz M X e q d r H A pa short ⟨Z,close⟩
  refine v L ne dim skew nz M X e A pa ?_ ?_
  · intro i mi x hx
    refine ⟨(short _ mi _ hx).1.trans (mul_le_mul_of_nonneg_right low
      (mul_nonneg (norm_nonneg _) pa.le)),?_⟩
    exact fun y hy => ((short _ mi _ hx).2 _ hy).trans
      (mul_le_mul_of_nonneg_right low (sq_nonneg _))
  intro i mi j mj u _ l _ x w t δ γ d _ e
  have pr : 0 ≤ r i x := norm_nonneg _
  have ps : 0 ≤ r j x := norm_nonneg _
  have hi : B*A ≤ γ := by linarith only [d,e,show 0 ≤ δ from dist_nonneg]
  let R := max (r i x*δ) (r j x*γ)
  have help (ρ θ : ℝ) (p : 0 ≤ ρ) (a : B*A ≤ θ) (u : ρ*θ ≤ R) :
      2*(K*(ρ*A)) ≤ ν*R := by
    linarith only [mul_le_mul_of_nonneg_right pay (mul_nonneg p pa.le),
      mul_le_mul_of_nonneg_left a (mul_nonneg pos.le p),mul_le_mul_of_nonneg_left u pos.le]
  have r₁ := help _ _ pr d (le_max_left ..)
  have r₂ := help _ _ ps hi (le_max_right ..)
  change _ ≤ ν*R
  linarith only [dist_triangle_right (q i x) (q j x) (Z x),close _ mi _ w.1,close _ mj _ t.1,r₁,r₂]

end Voronoi
