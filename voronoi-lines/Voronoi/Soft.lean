import Voronoi.Opposite

/-!
# Exact triples and quartets with small transverse separation on short chords
-/

namespace Voronoi
open Finset Exponent Exponent.Count Exponent.Nearest
open scoped Classical

/-- A short pair may have arbitrarily small transverse separation
relative to the full width. It suffices that its own transverse
fraction be comparable from below to that of the mark, and that
the lines turn by at most a constant times their transverse
separation divided by the full diameter. For quartets one deletion
must leave diameter at most K times the shortest chord. -/
theorem line_voronoi_short_chords (K : ℝ) (pK : 1 ≤ K) :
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
    let h := fun I : Finset ↥L => ⨆ p : ↥I × ↥I, H I p.1.val p.2.val
    (∀ I ∈ M, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      d I ≤ K * dist (q I i) (q I j) ∨
      (h I * dist (q I i) (q I j) ≤ K * max (H I i j) (H I j i) * d I ∧
       ∃ u ∈ j.val.direction, ∃ v ∈ i.val.direction,
         ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ min ‖u-v‖ ‖u+v‖ * d I ≤ K * max (H I i j) (H I j i))) →
    (∀ I ∈ M, I.card = 4 → ∃ z ∈ I, ∀ u ∈ I.erase z, ∀ v ∈ I.erase z,
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → dist (q I u) (q I v) ≤ K * dist (q I i) (q I j)) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  obtain ⟨C,k,p,c⟩ := line_voronoi_short_directions K pK
  refine ⟨C,k,p,?_⟩
  intro L ne dim skew nz M X e q d H h law shape
  refine c L ne dim skew nz M X e ?_ shape
  intro I m i l j r g
  rcases law I m i l j r g with big|⟨w,u,hu,v,hv,un,vn,z⟩
  · exact .inl big
  exact .inr ⟨u,hu,v,hv,un,vn,.inl ⟨w,z⟩⟩

end Voronoi
