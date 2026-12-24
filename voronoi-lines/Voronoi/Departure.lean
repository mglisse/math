import Voronoi.Departure.Price
import Voronoi.Incidence.Affine
import Voronoi.ContactPoints

/-!
# Repeated pairs at a fixed point per line
-/

namespace Voronoi
open scoped Classical
open Exponent Exponent.Nearest Departure

/-- Assign an arbitrary point Z to each line. At each of a fixed
number of separated angular steps the two winning feet are close to
each other and to their assigned points. No competitor is required
to come close to them. All line positions are allowed. -/
theorem line_voronoi_departure :
    ∃ (ε K : ℝ) (m : ℕ) (C : ℝ), 0 < ε ∧ ε ≤ 1/100 ∧ 2 ≤ K ∧ 1 ≤ m ∧ 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ nz : ∀ i : ↥L, Nonempty i.val,
    ∀ Z : ↥L → EuclideanSpace ℝ (Fin 3),
    ∀ N : EuclideanSpace ℝ (Fin 3), ‖N‖ = 1 →
    ∀ l u : Fin m → ℝ, (∀ k, 0 < l k) → (∀ k, l k ≤ u k) →
    (∀ ⦃k j⦄, k < j → K*u k ≤ l j) →
    ∀ E : Finset (↥L × ↥L),
    let q := fun (i : ↥L) (X : EuclideanSpace ℝ (Fin 3)) =>
      letI := nz i
      (EuclideanGeometry.orthogonalProjection i.val X : EuclideanSpace ℝ (Fin 3))
    (∀ e ∈ E, e.1 ≠ e.2 ∧ ∀ k, ∃ X Q : EuclideanSpace ℝ (Fin 3),
      let r := inner ℝ N (X-Q)
      let w := ‖X-Q-r • N‖
      0 < r ∧ w/r ∈ Set.Icc (l k) (u k) ∧ w/r ≤ ε ∧
      (∀ i : ↥L, (∀ j : ↥L, Metric.infDist X (i.val : Set _) ≤ Metric.infDist X (j.val : Set _)) ↔
        i = e.1 ∨ i = e.2) ∧
      ∀ i : ↥L, i = e.1 ∨ i = e.2 → dist (q i X) Q ≤ ε*w ∧ dist (q i X) (Z i) ≤ ε*w) →
    (E.card:ℝ) ≤ C * L.card * (1 + Real.log (1 + Real.log (L.card:ℝ))) := by
  obtain ⟨p⟩ := gauge
  obtain ⟨A⟩ := net p
  refine ⟨p.ε/2,p.K,A.steps,Repetition.constant A.coeff 0 1,half_pos p.pos,
    by linarith only [p.tiny],p.large,Nat.succ_pos _,
    Repetition.constant_pos (show 0 < A.coeff from Nat.succ_pos _) _ _,?_⟩
  intro L nonempty dim nz Z N unit l u pos valid gap E q obs
  choose S h using fun i : L => Lines.realization (dim i i.property)
  letI : LinearOrder ↥L := LinearOrder.lift' (Fintype.equivFin ↥L) (Fintype.equivFin ↥L).injective
  apply A.bound (Finset.card_pos.mpr nonempty)
  have size : (Finset.univ : Finset ↥L).card = L.card := by simp
  conv_rhs => rhs; rw [← size]
  refine A.arbitrary (Z:=Z) unit pos valid gap (Lines.distinct h) size.le
    (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩)
    (fun e m => (obs e m).1) ?_
  intro e m k
  obtain ⟨X,Q,pr,slope,cap,near,small⟩ := (obs e m).2 k
  letI : ∀ i : ↥L, Nonempty i.val := nz
  have win (i : L) : (∀ j, (S j).score X ≤ (S i).score X) ↔ i = e.1 ∨ i = e.2 := by
    refine Iff.trans (forall_congr' (fun j => ?_)) (near i)
    rw [Lines.distance (h i),Lines.distance (h j),← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      Site.distance,Site.distance]
    constructor <;> intro k <;> linarith only [k]
  have first := (win e.1).mpr (.inl rfl)
  have second := (win e.2).mpr (.inr rfl)
  refine ⟨X,Q,⟨pr,(pos k).trans_le slope.1,cap,?_,?_,(first _).antisymm (second _),?_⟩,slope⟩
  · intro i hi
    have a : q i X = (S i).foot X := Lines.projection (h i) X
    rw [← a]
    exact (small i hi).1
  · intro i hi
    have a : q i X = (S i).foot X := Lines.projection (h i) X
    rw [← a]
    exact (small i hi).2
  · intro i _ ne nf
    exact (first i).lt_of_not_ge (fun d => ((win i).mp (fun j => (first j).trans d)).elim ne nf)

end Voronoi
