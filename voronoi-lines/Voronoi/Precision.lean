import Voronoi.Precision.Features
import Voronoi.Precision.Bits

/-!
# Doubly exponential bands and variable angular separation
-/

namespace Voronoi
open scoped Classical

/-- Each pair pays for at most p+3 bands. At any given mark, it suffices
that *one* pair there has the required angular separation. -/
theorem line_voronoi_precision :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => Disjoint (i : Set (EuclideanSpace ℝ (Fin 3)))
        (j : Set (EuclideanSpace ℝ (Fin 3))) ∧ ¬i.Parallel j) →
    ∀ M : Finset (Finset ↥L), ∀ p : Finset ↥L → ℕ,
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∃ x : EuclideanSpace ℝ (Fin 3),
      (∀ i : L, i ∈ I ↔ i.val ∈ nearestLines L x) ∧
      ∃ i ∈ I, ∃ j ∈ I, ∃ u ∈ i.val.direction, ∃ v ∈ j.val.direction,
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ∀ J ∈ I.powersetCard 2,
          1 ≤ (2:ℝ)^(2^(p J) : ℕ)*min ‖u-v‖ ‖u+v‖) →
    (M.card : ℝ) ≤ C * ((∑ J ∈ M.biUnion (fun I => I.powersetCard 2), (p J+3):ℕ):ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  obtain ⟨C,k,p,v⟩ := Precision.estimate
  refine ⟨2*C,k,by positivity,?_⟩
  intro L ne dim skew M cost t
  choose A h using fun i : L => Lines.realization (dim i i.property)
  have sk := ContactOrder.skew h skew
  letI : LinearOrder ↥L := LinearOrder.lift' (Fintype.equivFin ↥L) (Fintype.equivFin ↥L).injective
  have n : 1 ≤ Fintype.card ↥L := by rw [Fintype.card_coe]; exact Finset.card_pos.mpr ne
  have a : 1 ≤ (L.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr ne : 1 ≤ L.card)
  have b := Real.log_nonneg a
  let D := (1 + Real.log (1 + Real.log (L.card:ℝ)))^k
  have d : 0 ≤ D := pow_nonneg (add_nonneg zero_le_one
    (Real.log_nonneg (le_add_of_nonneg_right b))) _
  let b₀ := cost ∘ @Precision.pair ↥L LinearOrder.toDecidableEq
  have ok : ∀ i ∈ M, Precision.Allowed A b₀ i := by
    intro i mi e me
    obtain ⟨_,_,x,mx,y,my,u,z,v,w,a,b,q⟩ := (t i mi).2
    exact ⟨x,mx,y,my,Precision.precise (q:=b₀ e) h z w a b (q _ (Precision.mem_pair me))⟩
  rw [mul_assoc (2:ℝ) C,mul_assoc (2:ℝ)]
  apply ContactOrder.mix (p:=fun j I => I.card = j+2 ∧ ∃ x, Exponent.Nearest.Exact A I x)
    (fun i l => (t i l).1)
  · intro i l _ q
    obtain ⟨X,y,_⟩ := (t i l).2
    exact ⟨q,X,fun x => (y x).trans ((Lines.nearest_iff h x).trans
      (Exponent.Nearest.exact_winners A X x))⟩
  intro j u w B sub ht
  have y := v n A sk j u w B ht b₀ (fun i mi => ok i (sub mi))
  rw [Fintype.card_coe] at y
  refine y.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ p.le) d)
  refine Nat.cast_le.mpr (Precision.charges cost sub ?_)
  exact fun i mi _ m => Finset.mem_biUnion.mpr ⟨i,mi,m⟩

/-- Uniform in A, with no bound on its size. -/
theorem line_voronoi_square :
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
    (∃ A : ℝ, 0 ≤ A ∧ ∀ I ∈ M, A*d I ≤ d I^2/h I ∧ d I^2/h I ≤ 2*A^2*d I) →
    (M.card : ℝ) ≤ C * ((M.biUnion fun I => I.powersetCard 2).card : ℝ) *
      (1 + Real.log (1 + Real.log (L.card:ℝ)))^k :=
  Precision.law.estimate Precision.bound

/-- The separation is required only for distinct unit direction vectors.
Parallel lines, intersections and ties of any multiplicity are allowed. -/
theorem line_voronoi_directions_total :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ q : ℕ, (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise (fun i j =>
      ∀ u ∈ i.direction, ∀ v ∈ j.direction, ‖u‖ = 1 → ‖v‖ = 1 →
        u ≠ v → 1 ≤ (2:ℝ)^(2^q : ℕ)*‖u-v‖) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard:ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
      C * (q+4:ℝ) * (L.card:ℝ)^2 * (1+Real.log (1+Real.log (L.card:ℝ)))^k := by
  obtain ⟨K,k,pos,b⟩ := Precision.all_counts
  refine ⟨_,k,Repetition.constant_pos pos 0 k,?_⟩
  intro L ne m q a
  obtain ⟨fin,mem,inc,v⟩ := b L ne m q a
  refine ⟨fin,mem,inc,?_⟩
  rw [← Nat.cast_add,← Nat.cast_add]
  exact Precision.convert_features (Finset.card_pos.mpr ne) v

/-- With polynomially separated directions (m = 0), or even with a
polylogarithmic number of bits in the reciprocal separation, only a
fixed power of the double logarithm is needed. Offsets are unrestricted. -/
theorem line_voronoi_polylog_bits_total :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ d m : ℕ, (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise (fun i j =>
      ∀ u ∈ i.direction, ∀ v ∈ j.direction, ‖u‖ = 1 → ‖v‖ = 1 →
        u ≠ v → 1 ≤ (L.card:ℝ)^(d*(Nat.log 2 L.card+1)^m)*‖u-v‖) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard:ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
      C * (d+m+5:ℝ) * (L.card:ℝ)^2 * (1+Real.log (1+Real.log (L.card:ℝ)))^k := by
  obtain ⟨C,k,p,h⟩ := line_voronoi_directions_total
  refine ⟨C*Repetition.second,k+1,mul_pos p Repetition.second_pos,?_⟩
  intro L ne m d a b
  obtain ⟨s,mem,inc,t⟩ := h L ne m (Precision.bands d a L.card) (fun _ x _ y w u f v g z e l =>
    (b x y w u f v g z e l).trans (mul_le_mul_of_nonneg_right
      (Precision.large _ _ _) (norm_nonneg _)))
  have pn := Finset.card_pos.mpr ne
  have n : 1 ≤ (L.card:ℝ) := by exact_mod_cast pn
  have g : 0 ≤ 1 + Real.log (1 + Real.log (L.card:ℝ)) :=
    add_nonneg zero_le_one (Real.log_nonneg (le_add_of_nonneg_right (Real.log_nonneg n)))
  have cost := mul_le_mul_of_nonneg_left (Precision.cost_bits pn d a) p.le
  refine ⟨s,mem,inc,t.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right cost (sq_nonneg _)) (pow_nonneg g k)).trans_eq ?_)⟩
  ring

/-- The separation is required only for distinct unit direction vectors.
Parallel lines, intersections and ties of any multiplicity are allowed. -/
theorem line_voronoi_directions :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ q : ℕ, (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise (fun i j =>
      ∀ u ∈ i.direction, ∀ v ∈ j.direction, ‖u‖ = 1 → ‖v‖ = 1 →
        u ≠ v → 1 ≤ (2:ℝ)^(2^q : ℕ)*‖u-v‖) →
    (lineDiagram L).Finite ∧ ((lineDiagram L).ncard:ℝ) ≤
      C * (q+4:ℝ) * (L.card:ℝ)^2 * (1+Real.log (1+Real.log (L.card:ℝ)))^k := by
  obtain ⟨C,k,p,h⟩ := line_voronoi_directions_total
  refine ⟨C,k,p,?_⟩
  intro L ne m q a
  obtain ⟨fin,_,_,v⟩ := h L ne m q a
  exact ⟨fin,le_trans ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg _))) v⟩

/-- With polynomially separated directions (m = 0), or even with a
polylogarithmic number of bits in the reciprocal separation, only a
fixed power of the double logarithm is needed. Offsets are unrestricted. -/
theorem line_voronoi_polylog_bits :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ d m : ℕ, (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise (fun i j =>
      ∀ u ∈ i.direction, ∀ v ∈ j.direction, ‖u‖ = 1 → ‖v‖ = 1 →
        u ≠ v → 1 ≤ (L.card:ℝ)^(d*(Nat.log 2 L.card+1)^m)*‖u-v‖) →
    (lineDiagram L).Finite ∧ ((lineDiagram L).ncard:ℝ) ≤
      C * (d+m+5:ℝ) * (L.card:ℝ)^2 * (1+Real.log (1+Real.log (L.card:ℝ)))^k := by
  obtain ⟨C,k,p,h⟩ := line_voronoi_polylog_bits_total
  refine ⟨C,k,p,?_⟩
  intro L ne m d a b
  obtain ⟨fin,_,_,v⟩ := h L ne m d a b
  exact ⟨fin,le_trans ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg _))) v⟩

end Voronoi
