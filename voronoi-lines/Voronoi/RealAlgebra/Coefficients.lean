import Voronoi.RealAlgebra.Thom

/-!
# Degrees and signs far from the origin

Only finitely many signs of coefficients are requested. These also
handle specializations to identically zero polynomials.
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

def Coeffs (p : R[X]) (σ τ : R →+* ℝ) : Prop :=
  ∀ k, Same (σ (p.coeff k)) (τ (p.coeff k))

noncomputable def coeffs (p : R[X]) : Finset R := p.support.image p.coeff

theorem of_coeffs (h : Agrees (coeffs p) σ τ) : Coeffs p σ τ := by
  intro k
  by_cases m : k ∈ p.support
  · exact h _ (mem_image_of_mem _ m)
  · simp only [mem_support_iff,not_not] at m
    rw [m,map_zero,map_zero]

theorem Coeffs.symm (h : Coeffs p σ τ) : Coeffs p τ σ := fun k => (h k).symm

theorem Coeffs.sign (h : Coeffs p σ τ) (k) :
    Same ((p.map σ).coeff k) ((p.map τ).coeff k) := by
  rw [coeff_map,coeff_map]; exact h k

theorem Coeffs.zero (h : Coeffs p σ τ) : p.map σ = 0 ↔ p.map τ = 0 := by
  simp only [Polynomial.ext_iff,coeff_zero]
  exact forall_congr' fun k => (h.sign k).zero

theorem Coeffs.degree_le (h : Coeffs p σ τ) : (p.map σ).natDegree ≤ (p.map τ).natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k lt
  exact (h.sign k).zero.mpr (coeff_eq_zero_of_natDegree_lt lt)

theorem Coeffs.degree (h : Coeffs p σ τ) : (p.map σ).natDegree = (p.map τ).natDegree :=
  h.degree_le.antisymm h.symm.degree_le

theorem Coeffs.leading (h : Coeffs p σ τ) :
    Same (p.map σ).leadingCoeff (p.map τ).leadingCoeff := by
  rw [leadingCoeff,leadingCoeff,h.degree]
  exact h.sign _

theorem Coeffs.constant (h : Coeffs p σ τ) (e : (p.map σ).natDegree = 0) (x y : ℝ) :
    Same (up σ x p) (up τ y p) := by
  rw [at_real,at_real,eq_C_of_natDegree_eq_zero e,
    eq_C_of_natDegree_eq_zero (h.degree.symm.trans e),eval_C,eval_C]
  exact h.sign _

theorem Coeffs.far (h : Coeffs p σ τ) :
    ∀ᶠ x in atTop, Same (up σ x p) (up τ x p) := by
  by_cases e : (p.map σ).natDegree = 0
  · exact Eventually.of_forall fun x => h.constant e x x
  have ps := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero e)
  have pt := natDegree_pos_iff_degree_pos.mp
    (Nat.pos_of_ne_zero (show (p.map τ).natDegree ≠ 0 by rwa [← h.degree]))
  have nz := leadingCoeff_ne_zero.mpr (ne_zero_of_degree_gt ps)
  rcases nz.lt_or_gt with neg|pos
  · filter_upwards [((p.map σ).tendsto_atBot_of_leadingCoeff_nonpos ps neg.le)
      (eventually_lt_atBot 0),((p.map τ).tendsto_atBot_of_leadingCoeff_nonpos pt
        (h.leading.neg.mp neg).le) (eventually_lt_atBot 0)] with x a b
    exact .of_neg a b
  · filter_upwards [((p.map σ).tendsto_atTop_of_leadingCoeff_nonneg ps pos.le)
      (eventually_gt_atTop 0),((p.map τ).tendsto_atTop_of_leadingCoeff_nonneg pt
        (h.leading.pos.mp pos).le) (eventually_gt_atTop 0)] with x a b
    exact .of_pos a b

noncomputable def data (s : Finset R[X]) : Finset R :=
  s.biUnion fun p => coeffs p ∪ coeffs (p.comp (-X))

theorem info (h : Agrees (data s) σ τ) (hp : p ∈ s) :
    Coeffs p σ τ ∧ Coeffs (p.comp (-X)) σ τ := by
  have z : Agrees (coeffs p ∪ coeffs (p.comp (-X))) σ τ :=
    h.mono (fun _ m => mem_biUnion.mpr ⟨p,hp,m⟩)
  exact ⟨of_coeffs z.left,of_coeffs z.right⟩

theorem end_signs (h : Agrees (data s) σ τ) (x : ℝ) :
    ∃ B, -B < x ∧ x < B ∧ Agrees s (up σ B) (up τ B) ∧ Agrees s (up σ (-B)) (up τ (-B)) := by
  have far : ∀ᶠ B in atTop, ∀ p ∈ s,
      Same (up σ B p) (up τ B p) ∧ Same (up σ (-B) p) (up τ (-B) p) := by
    refine (s.eventually_all).mpr ?_
    intro p hp
    obtain ⟨v,w⟩ := info h hp
    filter_upwards [v.far,w.far] with B l r
    rw [at_real,at_real,map_comp,map_comp,Polynomial.map_neg,Polynomial.map_neg,
      map_X,map_X,eval_comp,eval_comp,eval_neg,eval_X] at r
    exact ⟨l,r⟩
  obtain ⟨B,hB,g⟩ := ((eventually_gt_atTop |x|).and far).exists
  exact ⟨B,(abs_lt.mp hB).1,(abs_lt.mp hB).2,fun p hp => (g p hp).1,fun p hp => (g p hp).2⟩

end Voronoi.RealAlgebra
