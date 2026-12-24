import Voronoi.Cylinder.Arbitrary
import Voronoi.Incidence.Affine
import Voronoi.ContactPoints

/-!
# A linear bound with bounded contact travel and a small product
-/

namespace Voronoi
open scoped Classical
open Exponent Exponent.Nearest Cylinder

/-- Fix a length H. At each observation the first contact is within H
of O and r θ ≤ H. The product of H with the chord length must be small
compared with (r θ)². The chord lengths can vary independently. -/
theorem line_voronoi_cylinder :
    ∃ (ε K : ℝ) (m C : ℕ), 0 < ε ∧ ε ≤ 1/100 ∧ 2 ≤ K ∧ 1 ≤ m ∧ 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ nz : ∀ i : ↥L, Nonempty i.val,
    ∀ O N : EuclideanSpace ℝ (Fin 3), ‖N‖ = 1 →
    ∀ H : ℝ, 0 < H →
    ∀ l u : Fin m → ℝ, (∀ k, 0 < l k) → (∀ k, l k ≤ u k) → (∀ k, u k ≤ ε) →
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
      r*θ ≤ H ∧ dist (q e.1 X) O ≤ H ∧ H*dist (q e.2 X) (q e.1 X) ≤ ε*(r*θ)^2) →
    E.card ≤ C * L.card := by
  obtain ⟨p⟩ := Departure.gauge
  obtain ⟨P⟩ := Departure.net p
  refine ⟨p.ε/64,32*p.K,Cylinder.windows P,Cylinder.cost P + 1,
    by linarith only [p.pos],by linarith only [p.tiny],by linarith only [p.large],
    Nat.succ_pos _,Nat.succ_pos _,?_⟩
  intro L dim nz O N unit H _pos l u low valid cap gap E q obs
  choose S h using fun i : L => Lines.realization (dim i i.property)
  have size : (Finset.univ : Finset ↥L).card = L.card := by simp
  refine (le_trans ?_ (Nat.mul_le_mul_right L.card (Nat.le_succ (Cylinder.cost P))))
  conv_rhs => rhs; rw [← size]
  refine Cylinder.arbitrary (O:=O) (N:=N) (S:=H) (l₀:=l) (z₀:=u) P rfl unit low valid cap gap
    (Lines.distinct h)
    (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩)
    (fun e m => (obs e m).1) ?_
  intro e m k
  obtain ⟨X,pr,slope,near,reach,pin,product⟩ := (obs e m).2 k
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
  refine ⟨X,‖R‖,dist (‖R‖⁻¹ • R) N,⟨pR,?_,?_,?_,?_,?_,(first _).antisymm (second _),?_⟩,?_⟩
  · rw [Site.residual,← qi]
  · rw [Site.normal,Site.residual,← qi]
  · unfold R
    rw [← dist_eq_norm]
    exact reach
  · rw [← qi,← dist_eq_norm]
    exact pin
  · unfold R
    rw [← qi,← qj,← dist_eq_norm,← dist_eq_norm]
    exact product
  · intro i _ ne nf
    exact (first i).lt_of_not_ge (fun d => ((win i).mp (fun j => (first j).trans d)).elim ne nf)
  · unfold R
    rw [← dist_eq_norm]
    exact slope

end Voronoi
