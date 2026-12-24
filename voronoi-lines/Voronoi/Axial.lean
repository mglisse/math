import Voronoi.Axial.Frames
import Voronoi.ContactOrder.Affine

/-!
# A linear angular test with the reference point free to move
-/

namespace Voronoi
open scoped Classical
open Exponent Exponent.Nearest Axial

/-- Only the winning feet and the distances to the other lines have
to be small relative to the transverse coordinate of the center.
Each observation may use a different Q. Lines may intersect. -/
theorem line_voronoi_axial :
    ∃ (ε K : ℝ) (m C : ℕ), 0 < ε ∧ ε ≤ 1/100 ∧ 2 ≤ K ∧ 1 ≤ m ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))).Pairwise
      (fun i j => ¬i.Parallel j) →
    ∀ nz : ∀ i : ↥L, Nonempty i.val,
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
      (∀ i : ↥L, i = e.1 ∨ i = e.2 → dist (q i X) Q ≤ ε*w) ∧
      ∀ i : ↥L, Metric.infDist Q (i.val : Set _) ≤ ε*w) →
    E.card ≤ C*L.card := by
  obtain ⟨p⟩ := parameters
  obtain ⟨M⟩ := mesh_exists p
  refine ⟨p.ε,p.K,M.steps,M.cost,p.pos,p.tiny,p.large,Nat.succ_pos _,?_⟩
  intro L dim sep nz N unit l u pos valid gap E q obs
  choose A h using fun i : L => Lines.realization (dim i i.property)
  have D : Directions Finset.univ A := by
    have eq (i : L) : Lines.affine (A i) = i.val :=
      SetLike.coe_injective ((Lines.affine_range _).symm.trans (h i))
    intro i j _ _ ne
    have z : ¬(Lines.affine (A i)).Parallel (Lines.affine (A j)) := by
      rw [eq,eq]
      exact sep i.property j.property (fun e => ne (Subtype.ext e))
    exact ⟨fun e => z (ContactOrder.parallel_units (.inl e)),
      fun e => z (ContactOrder.parallel_units (.inr e))⟩
  have I : Axial.Intervals p l u := ⟨pos,valid,gap⟩
  rw [← Fintype.card_coe L,← Finset.card_univ]
  refine M.count unit I D (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩)
    (fun e m => (obs e m).1) ?_
  intro e m k
  obtain ⟨X,Q,pr,slope,cap,near,small,close⟩ := (obs e m).2 k
  letI : ∀ i : ↥L, Nonempty i.val := nz
  have win (i : L) : (∀ j, (A j).score X ≤ (A i).score X) ↔ i = e.1 ∨ i = e.2 := by
    refine Iff.trans (forall_congr' (fun j => ?_)) (near i)
    rw [Lines.distance (h i),Lines.distance (h j),← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      Site.distance,Site.distance]
    constructor <;> intro k <;> linarith only [k]
  have first := (win e.1).mpr (.inl rfl)
  have second := (win e.2).mpr (.inr rfl)
  refine ⟨X,Q,⟨pr,(pos k).trans_le slope.1,cap,?_,?_,(first _).antisymm (second _),?_⟩,slope⟩
  · intro i hi
    have a : q i X = (A i).foot X := Lines.projection (h i) X
    rw [← a]
    exact small i hi
  · intro i _
    rw [← Lines.distance (h i)]
    exact close i
  · intro i _ ne nf
    exact (first i).lt_of_not_ge (fun d => ((win i).mp (fun j => (first j).trans d)).elim ne nf)

end Voronoi
