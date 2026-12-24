import Voronoi.Offers.Fee
import Voronoi.Incidence.Affine
import Voronoi.ContactPoints

/-!
# Repeated pairs supported by finite sets of possible contact positions
-/

namespace Voronoi
open scoped Classical
open Finset Exponent Exponent.Nearest Departure

/-- Each pair chooses one available point at each endpoint and keeps
these choices throughout a list of separated angles. Different pairs
may use different points on the same line. We count each ordered
pair once, and charge only the total number of available points. -/
theorem line_voronoi_offers :
    ∃ (ε K : ℝ) (m : ℕ) (C : ℝ), 0 < ε ∧ ε ≤ 1/100 ∧ 2 ≤ K ∧ 1 ≤ m ∧ 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ nz : ∀ i : ↥L, Nonempty i.val,
    ∀ Z : ↥L → Finset (EuclideanSpace ℝ (Fin 3)),
    ∀ N : EuclideanSpace ℝ (Fin 3), ‖N‖ = 1 →
    ∀ l u : Fin m → ℝ, (∀ k, 0 < l k) → (∀ k, l k ≤ u k) →
    (∀ ⦃k j⦄, k < j → K*u k ≤ l j) →
    ∀ E : Finset (↥L × ↥L),
    let q := fun (i : ↥L) (X : EuclideanSpace ℝ (Fin 3)) =>
      letI := nz i
      (EuclideanGeometry.orthogonalProjection i.val X : EuclideanSpace ℝ (Fin 3))
    (∀ e ∈ E, e.1 ≠ e.2 ∧ ∃ T : ↥L → EuclideanSpace ℝ (Fin 3),
      (∀ i, i = e.1 ∨ i = e.2 → T i ∈ Z i) ∧
      ∀ k, ∃ X Q : EuclideanSpace ℝ (Fin 3),
      let r := inner ℝ N (X-Q)
      let w := ‖X-Q-r • N‖
      0 < r ∧ w/r ∈ Set.Icc (l k) (u k) ∧ w/r ≤ ε ∧
      (∀ i : ↥L, (∀ j : ↥L, Metric.infDist X (i.val : Set _) ≤ Metric.infDist X (j.val : Set _)) ↔
        i = e.1 ∨ i = e.2) ∧
      ∀ i : ↥L, i = e.1 ∨ i = e.2 → dist (q i X) Q ≤ ε*w ∧ dist (q i X) (T i) ≤ ε*w) →
    (E.card:ℝ) ≤ C * (∑ i, ((Z i).card : ℝ)) * (1 + Real.log (1 + Real.log (L.card:ℝ))) := by
  obtain ⟨p⟩ := gauge
  obtain ⟨A⟩ := net p
  refine ⟨p.ε/4,p.K,A.steps,Repetition.constant (2*A.coeff+1) 0 1,by have := p.pos; positivity,
    by linarith only [p.tiny],p.large,Nat.succ_pos _,
    Repetition.constant_pos (show 0 < 2*A.coeff+1 from Nat.succ_pos _) _ _,?_⟩
  intro L nonempty dim nz Z N unit l u pos valid gap E q obs
  choose S h using fun i : L => Lines.realization (dim i i.property)
  letI : LinearOrder ↥L := LinearOrder.lift' (Fintype.equivFin ↥L) (Fintype.equivFin ↥L).injective
  let ι := Σ i : ↥L, ↥(Z i)
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let V : Finset ι := univ
  let label : ι → ↥L := fun i => i.1
  let point : ι → R3 := fun i => i.2.val
  have size : (V.card:ℝ) = ∑ i, ((Z i).card:ℝ) := by
    simp [V,ι,Fintype.card_sigma]
  rw [← size]
  apply Offers.bound A (card_pos.mpr nonempty)
  · have c : E.card ≤ L.card^2 := by
      simpa only [Fintype.card_prod,Fintype.card_coe,pow_two] using card_le_univ E
    exact c.trans (Nat.pow_le_pow_right (card_pos.mpr nonempty) (by decide))
  refine Offers.arbitrary (V:=V) (p:=label) (Z:=point) A unit pos valid gap
    (Lines.distinct h) le_rfl (fun e m => (obs e m).1) ?_
  intro e m
  obtain ⟨_,T,cert,read⟩ := obs e m
  refine ⟨T,fun i a => ⟨⟨i,T i,cert i a⟩,mem_univ _,rfl,rfl⟩,?_⟩
  intro k
  obtain ⟨X,Q,pr,slope,cap,near,small⟩ := read k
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
