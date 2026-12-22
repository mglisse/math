import Voronoi.Local
import Voronoi.Forks.Colors
import Voronoi.Forks.Words

/-!
# Unrestricted witnesses and nearby branches of pressure intervals
-/

namespace Voronoi
open scoped Classical

/-- Only the different colors used by one pair enter its contribution. -/
theorem line_voronoi_fork_colors {K : ℝ} (pk : 2 ≤ K) :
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
    let t := fun I => d I^2/h I
    let close := fun I J : Finset ↥L =>
      Metric.diam ((q I '' (I : Set ↥L)) ∪ (q J '' (J : Set ↥L))) ≤ 1024*d J
    let fork := fun I J W : Finset ↥L =>
      K*d I < d J ∧ d J < d W ∧ K*t J < d W ∧ K*t W < t I ∧
        close I J ∧ close J W ∧ close I W
    ∀ c : Finset ↥L → ℕ,
    (∀ I ∈ M, ∀ J ∈ M, ∀ W ∈ M, fork I J W → c I = c J → c I ≠ c W) →
    (M.card : ℝ) ≤ C *
      ((∑ e ∈ M.biUnion (fun I => I.powersetCard 2),
        ((M.filter fun I => e ⊆ I).image c).card : ℕ) : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  obtain ⟨C,k,p,v⟩ := Local.estimate pk
  refine ⟨C,k,p,?_⟩
  intro L ne dim skew nz M X ok q d h t close fork c colors
  have a : Forks.Proper K M q d t c := by
    intro i mi j mj l ml f
    exact colors _ mi _ mj _ ml ⟨f.left,f.later,f.middle,f.right,f.ij,f.jk,f.ik⟩
  rw [mul_right_comm C]
  refine Forks.count (M:=M) (c:=c) ?_
  intro b
  rw [mul_right_comm C]
  exact v L ne dim skew nz _ X (fun _ m => ok _ (Finset.mem_filter.mp m).1) (a.free b)

/-- Height counts edges. The constant and exponent are independent of m. -/
theorem line_voronoi_forks {K : ℝ} (pk : 2 ≤ K) :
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
    let t := fun I => d I^2/h I
    let close := fun I J : Finset ↥L =>
      Metric.diam ((q I '' (I : Set ↥L)) ∪ (q J '' (J : Set ↥L))) ≤ 1024*d J
    let fork := fun I J W : Finset ↥L =>
      K*d I < d J ∧ d J < d W ∧ K*t J < d W ∧ K*t W < t I ∧
        close I J ∧ close J W ∧ close I W
    ∀ m : ℕ, (¬ ∃ f : List Bool → Finset ↥L,
      (∀ w : List Bool, w.length ≤ m → f w ∈ M) ∧
      ∀ w : List Bool, w.length < m →
        fork (f w) (f (w ++ [false])) (f (w ++ [true]))) →
    (M.card : ℝ) ≤ C * m * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  obtain ⟨C,k,p,v⟩ := line_voronoi_fork_colors pk
  refine ⟨C,k,p,?_⟩
  intro L ne dim skew nz M X ok q d h t close fork m out
  have b : ∀ i ∈ M, ¬ Forks.Deep K M q d t m i := by
    intro i _ z
    obtain ⟨f,_,mem,a⟩ := z.words
    apply out
    refine ⟨f,mem,?_⟩
    intro w r
    have e := a _ r
    exact ⟨e.left,e.later,e.middle,e.right,e.ij,e.jk,e.ik⟩
  obtain ⟨c,l,a⟩ := Forks.colors b
  have j := v L ne dim skew nz M X ok c (by
    intro i mi j mj u mu z
    exact Forks.proper a _ mi _ mj _ mu ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,
      z.2.2.2.2.2.1,z.2.2.2.2.2.2⟩)
  have x : 1 ≤ (L.card:ℝ) := by exact_mod_cast (Finset.card_pos.mpr ne : 1 ≤ L.card)
  have y := Real.log_nonneg (le_add_of_nonneg_right (a:=1) (Real.log_nonneg x))
  rw [mul_assoc C (m:ℝ)]
  apply j.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (add_nonneg zero_le_one y) _)
  apply mul_le_mul_of_nonneg_left _ p.le
  exact_mod_cast Forks.charge_le l

end Voronoi
