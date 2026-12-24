import Voronoi.Powers.Reduced

/-!
# Exact triples and quartets with widths in a common power range
-/

namespace Voronoi
open Finset Exponent Exponent.Count Exponent.Nearest
open scoped Classical

/-- At each mark choose a real number R ≥ 2. Every pair of contacts
at this mark has transverse width at most 2/R times its length and
at least 1/R^k times the diameter. Only the exponent k is common.
The constants are absolute and the price is logarithmic in k. -/
theorem line_voronoi_width_powers :
    ∃ (C : ℝ) (j : ℕ), 0 < C ∧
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
    let W := fun (I : Finset ↥L) (i j : ↥L) => max (H I i j) (H I j i)
    ∀ k : ℕ, (∀ I ∈ M, ∃ R : ℝ, 2 ≤ R ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      R * W I i j ≤ 2 * dist (q I i) (q I j) ∧ d I ≤ R^k * W I i j) →
    (M.card : ℝ) ≤ C * (((Nat.log 2 k+3 : ℕ) : ℝ) * (M.biUnion fun I => I.powersetCard 2).card) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^j := by
  obtain ⟨C,j,p,c⟩ := Flight.transfer_factor (G:=Powers.Cost) Powers.uniform
  refine ⟨C,j,p,?_⟩
  intro L ne dim skew nz M X e q d H W k law
  apply c L ne dim skew M X e (Nat.log 2 k+3)
  intro _ n A a sk l pl cap B sub s same
  let S : Sample R3 := ⟨↥L,n,A,sk,l,pl,cap,B,s⟩
  obtain ⟨f,size,_,_,gap⟩ := Flight.coordinates nz X n a sk pl cap same
  apply Powers.of_power (S:=S) k
  intro i mi
  obtain ⟨R,b,h⟩ := law i (sub mi)
  refine ⟨R,b,?_⟩
  intro x y g
  have side (x y : ↥L) : ‖ShortPairs.side S i x y‖ = H i x y := by
    have r := gap i mi x y
    rw [Flight.width_eq] at r
    exact r
  rw [Powers.width,side,side,Clusters.length_dist,f i mi,f i mi,size i mi]
  exact h _ g.left _ g.right g.ne

/-- For triples, only a chord shorter than half the contact diameter
needs to satisfy the width test. There is at most one such chord. -/
theorem line_voronoi_triple_widths :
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
    ∀ k : ℕ, (∀ I ∈ M, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      2 * dist (q I i) (q I j) < d I → d I ≤ (2*d I/h I)^k * W I i j) →
    (M.card : ℝ) ≤ C * (((Nat.log 2 (k+5)+4 : ℕ) : ℝ) * (M.biUnion fun I => I.powersetCard 2).card) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^j := by
  obtain ⟨C,j,p,c⟩ := Flight.transfer_factor (G:=Powers.Checked) Powers.few
  refine ⟨C,j,p,?_⟩
  intro L ne dim skew nz M X e q d H W h k law
  apply c L ne dim skew M X (fun I mi => ⟨.inl (e I mi).1,(e I mi).2⟩) (Nat.log 2 (k+5)+4)
  intro _ n A a sk l pl cap B sub s same
  let S : Sample R3 := ⟨↥L,n,A,sk,l,pl,cap,B,s⟩
  obtain ⟨f,size,_,_,gap⟩ := Flight.coordinates nz X n a sk pl cap same
  refine ⟨k,rfl,?_⟩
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
  rw [Powers.width,side,side,value,size i mi]
  change Powers.ShortAt S i x y at small
  rw [Powers.ShortAt,Clusters.length_dist,f i mi,f i mi,size i mi] at small
  exact law i (sub mi) x g.left y g.right g.ne small

end Voronoi
