import Voronoi.Incline.Arbitrary
import Voronoi.Incidence.Affine
import Voronoi.ContactPoints

/-!
# Repeated pairs with distance to the origin quadratic in the turn
-/

namespace Voronoi
open scoped Classical
open Exponent Exponent.Nearest Incline

/-- Let H be a common angular scale for the separation between
the two contacts. At a turn of size θ ≥ H the contacts may be
at distance of order r θ²/H from O. No conditions are placed on
the directions or the other lines. -/
theorem line_voronoi_incline :
    ∃ (ε K : ℝ) (m : ℕ) (C : ℝ), 0 < ε ∧ ε ≤ 1/100 ∧ 2 ≤ K ∧ 1 ≤ m ∧ 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ nz : ∀ i : ↥L, Nonempty i.val,
    ∀ O N : EuclideanSpace ℝ (Fin 3), ‖N‖ = 1 →
    ∀ H : ℝ, 0 < H →
    ∀ l u : Fin m → ℝ, (∀ k, H ≤ l k) → (∀ k, l k ≤ u k) → (∀ k, u k ≤ ε) →
    (∀ ⦃k j⦄, k < j → K*u k ≤ l j) →
    ∀ E : Finset (↥L × ↥L),
    let q := fun (i : ↥L) (X : EuclideanSpace ℝ (Fin 3)) =>
      letI := nz i
      (EuclideanGeometry.orthogonalProjection i.val X : EuclideanSpace ℝ (Fin 3))
    (∀ e ∈ E, e.1 ≠ e.2 ∧ ∀ k, ∃ X : EuclideanSpace ℝ (Fin 3),
      let r := dist X (q e.1 X)
      let θ := dist (r⁻¹ • (X-q e.1 X)) N
      0 < r ∧ θ ∈ Set.Icc (l k) (u k) ∧
      (∀ i : ↥L, (∀ j : ↥L, Metric.infDist X (i.val : Set _) ≤ Metric.infDist X (j.val : Set _)) ↔
        i = e.1 ∨ i = e.2) ∧
      dist (q e.2 X) (q e.1 X) ≤ ε*r*H ∧ dist (q e.1 X) O * H ≤ ε*r*θ^2) →
    (E.card:ℝ) ≤ C * L.card * (1 + Real.log (1 + Real.log (L.card:ℝ))) := by
  obtain ⟨p⟩ := Departure.gauge
  have ps : 1 ≤ Incline.steps := by unfold Incline.steps; omega
  have pc : 0 < Incline.coeff := by unfold Incline.coeff; omega
  refine ⟨p.ε/2,8*p.K,Incline.steps,Repetition.constant Incline.coeff 0 1,half_pos p.pos,
    by linarith only [p.tiny],by linarith only [p.large],ps,
    Repetition.constant_pos pc _ _,?_⟩
  intro L nonempty dim nz O N _unit H pos l u low valid cap gap E q obs
  choose S h using fun i : L => Lines.realization (dim i i.property)
  letI : LinearOrder ↥L := LinearOrder.lift' (Fintype.equivFin ↥L) (Fintype.equivFin ↥L).injective
  apply Incline.bound (Finset.card_pos.mpr nonempty)
  have size : (Finset.univ : Finset ↥L).card = L.card := by simp
  conv_rhs => rhs; rw [← size]
  refine Incline.arbitrary (O:=O) (N:=N) (C:=p) pos low valid cap gap (Lines.distinct h) size.le
    (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩)
    (fun e m => (obs e m).1) ?_
  intro e m k
  obtain ⟨X,pr,slope,near,chord,travel⟩ := (obs e m).2 k
  letI : ∀ i : ↥L, Nonempty i.val := nz
  have win (i : L) : (∀ j, (S j).score X ≤ (S i).score X) ↔ i = e.1 ∨ i = e.2 := by
    refine Iff.trans (forall_congr' (fun j => ?_)) (near i)
    rw [Lines.distance (h i),Lines.distance (h j),← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      Site.distance,Site.distance]
    constructor <;> intro k <;> linarith only [k]
  have first := (win e.1).mpr (.inl rfl)
  have second := (win e.2).mpr (.inr rfl)
  let R := X-q e.1 X
  have pR : 0 < ‖R‖ := by rw [← dist_eq_norm]; exact pr
  have qi : q e.1 X = (S e.1).foot X := Lines.projection (h _) X
  have qj : q e.2 X = (S e.2).foot X := Lines.projection (h _) X
  refine ⟨X,Frame.direction R,‖R‖,‖Frame.direction R-N‖,
    ⟨pR,Frame.dir_unit pR,?_,rfl,?_,?_,(first _).antisymm (second _),?_⟩,?_⟩
  · rw [← Frame.dir_eq pR,Site.residual,← qi]
  · rw [← qi,← qj,← dist_eq_norm,← dist_eq_norm]
    exact chord
  · rw [← qi,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm]
    exact travel
  · intro i _ ne nf
    exact (first i).lt_of_not_ge (fun d => ((win i).mp (fun j => (first j).trans d)).elim ne nf)
  · rw [← dist_eq_norm]; exact slope

end Voronoi
