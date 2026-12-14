import Mathlib.Algebra.Polynomial.CancelLeads
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-!
# Signs and specialization of one real variable

Use an arbitrary commutative coefficient ring. Later this will itself
be a polynomial ring over all functions of the input parameters.
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

structure Same (a b : ℝ) : Prop where
  pos : 0 < a ↔ 0 < b
  neg : a < 0 ↔ b < 0

namespace Same

@[refl] theorem refl (x : ℝ) : Same x x := ⟨Iff.rfl,Iff.rfl⟩
@[symm] theorem symm (h : Same a b) : Same b a := ⟨h.pos.symm,h.neg.symm⟩
theorem trans (h : Same a b) (g : Same b c) : Same a c :=
  ⟨h.pos.trans g.pos,h.neg.trans g.neg⟩
theorem zero (h : Same a b) : a = 0 ↔ b = 0 := by
  simp only [eq_iff_le_not_lt,← not_lt,h.pos,h.neg]

theorem of_pos (h : 0 < a) (g : 0 < b) : Same a b :=
  ⟨iff_of_true h g,iff_of_false h.not_gt g.not_gt⟩

theorem of_neg (h : a < 0) (g : b < 0) : Same a b :=
  ⟨iff_of_false h.not_gt g.not_gt,iff_of_true h g⟩

theorem negate (h : Same a b) : Same (-a) (-b) :=
  ⟨by simpa using h.neg,by simpa using h.pos⟩

theorem mul (h : Same a b) (g : Same c d) : Same (a*c) (b*d) := by
  constructor <;> simp only [mul_pos_iff,mul_neg_iff,h.pos,h.neg,g.pos,g.neg]

theorem cancel (h : Same a b) (ne : a ≠ 0) (g : Same (a*c) (b*d)) : Same c d := by
  rcases ne.lt_or_gt with lt|lt
  · have l := h.neg.mp lt
    have q := g.neg
    have r := g.pos
    simp [mul_pos_iff,mul_neg_iff,lt,l,l.not_gt,lt.not_gt] at q r
    exact ⟨q,r⟩
  · have l := h.pos.mp lt
    have q := g.pos
    have r := g.neg
    simp [mul_neg_iff,lt,l,l.not_gt,lt.not_gt] at q r
    exact ⟨q,r⟩

end Same

def Agrees (U : Finset R) (σ τ : R →+* ℝ) : Prop :=
  ∀ p ∈ U, Same (σ p) (τ p)

namespace Agrees
variable {U V : Finset R} {γ : R →+* ℝ}
theorem symm (h : Agrees U σ τ) : Agrees U τ σ := fun p hp => (h p hp).symm
theorem refl (U : Finset R) (σ : R →+* ℝ) : Agrees U σ σ := fun _ _ => .refl _
theorem trans (h : Agrees U σ τ) (g : Agrees U τ γ) : Agrees U σ γ :=
  fun p hp => (h p hp).trans (g p hp)
theorem mono (h : Agrees U σ τ) (sub : V ⊆ U) : Agrees V σ τ := fun p hp => h p (sub hp)
theorem left [DecidableEq R] (h : Agrees (U ∪ V) σ τ) : Agrees U σ τ := h.mono Finset.subset_union_left
theorem right [DecidableEq R] (h : Agrees (U ∪ V) σ τ) : Agrees V σ τ := h.mono Finset.subset_union_right
theorem union [DecidableEq R] (h : Agrees U σ τ) (g : Agrees V σ τ) : Agrees (U ∪ V) σ τ :=
  fun p hp => (Finset.mem_union.mp hp).elim (h p) (g p)
end Agrees

noncomputable def up (σ : R →+* ℝ) (x : ℝ) : R[X] →+* ℝ :=
  (evalRingHom x).comp (mapRingHom σ)

theorem at_real (σ : R →+* ℝ) (x : ℝ) (p : R[X]) :
    up σ x p = (p.map σ).eval x := rfl

@[simp] theorem up_C (σ : R →+* ℝ) (x : ℝ) (v : R) : up σ x (C v) = σ v := by
  rw [at_real,map_C,eval_C]

@[simp] theorem up_X (σ : R →+* ℝ) (x : ℝ) : up σ x X = x := by rw [at_real,map_X,eval_X]

theorem continuous_up (σ : R →+* ℝ) (p : R[X]) : Continuous fun x => up σ x p :=
  (p.map σ).continuous

theorem deriv_up (σ : R →+* ℝ) (p : R[X]) (x : ℝ) :
    HasDerivAt (fun y => up σ y p) (up σ x (derivative p)) x := by
  rw [at_real,← derivative_map]
  exact (p.map σ).hasDerivAt _

theorem mean_value (σ : R →+* ℝ) (p : R[X]) (lt : a < b) :
    ∃ c ∈ Ioo a b, up σ b p-up σ a p = up σ c (derivative p)*(b-a) := by
  obtain ⟨c,m,h⟩ := exists_hasDerivAt_eq_slope (fun x => up σ x p)
    (fun x => up σ x (derivative p)) lt (continuous_up _ _).continuousOn
    (fun x _ => deriv_up _ _ _)
  exact ⟨c,m,((eq_div_iff (sub_pos.mpr lt).ne').mp h).symm⟩

end Voronoi.RealAlgebra
