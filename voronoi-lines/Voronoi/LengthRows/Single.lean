import Voronoi.LengthRows.Count

/-!
# A single exponential for powers of the chord length
-/

namespace Voronoi
open Finset Exponent Exponent.Count Exponent.Nearest
open scoped Classical

/-- At each triple let d denote the diameter of the three contacts
and h the greatest distance from a contact to a participating line.
Whenever a chord is shorter than half the contact diameter, assume
it has length at least d*(h/(2*d))^k. The dependence on k is
logarithmic. There is no directional hypothesis on that chord. -/
theorem line_voronoi_triple_lengths_single :
    ∃ C : ℕ,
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
    let h := fun I : Finset ↥L => ⨆ p : ↥I × ↥I, H I p.1.val p.2.val
    ∀ k : ℕ, (∀ I ∈ M, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      2 * dist (q I i) (q I j) < d I →
      d I ≤ (2*d I/h I)^k * dist (q I i) (q I j)) →
    M.card ≤ (Nat.log 2 (k+1)+1) * (M.biUnion fun I => I.powersetCard 2).card *
      2^(((sInf {j : ℕ | L.card ≤ hyperoperation 4 2 j})+2)^C) := by
  obtain ⟨C,c⟩ := PowerRange.transfer (G:=Lengths.Cost) (LengthRows.count none)
  refine ⟨C,?_⟩
  intro L ne dim skew nz M X e q d H h k law
  apply c L ne dim skew M X (fun I mi => ⟨.inl (e I mi).1,(e I mi).2⟩) (Lengths.fee k)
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
  change Powers.ShortAt S i x y at small
  rw [Powers.ShortAt,Clusters.length_dist,f i mi,f i mi,size i mi] at small
  rw [value,Clusters.length_dist,f i mi,f i mi,size i mi]
  exact law i (sub mi) x g.left y g.right g.ne small

end Voronoi
