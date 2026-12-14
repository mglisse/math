import Voronoi.RealAlgebra.Signs

/-!
# Convexity of derivative sign conditions

At one end of the interval some nonzero values are allowed to
vanish. The remaining half-open interval still has one sign vector.
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

def ClosedUnderDeriv (s : Finset R[X]) : Prop :=
  ∀ p ∈ s, derivative p ∈ s

noncomputable def enrich (s : Finset R[X]) :=
  s.biUnion fun p => (Finset.range (p.natDegree+2)).image fun k => derivative^[k] p

theorem enrich_contains (s : Finset R[X]) : s ⊆ enrich s := by
  intro p hp
  exact mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩

theorem enrich_closed (s : Finset R[X]) : ClosedUnderDeriv (enrich s) := by
  intro p hp
  obtain ⟨q,hq,m⟩ := mem_biUnion.mp hp
  obtain ⟨k,hk,rfl⟩ := mem_image.mp m
  refine mem_biUnion.mpr ⟨q,hq,mem_image.mpr ?_⟩
  by_cases lt : k ≤ q.natDegree
  · exact ⟨k+1,mem_range.mpr (by omega),Function.iterate_succ_apply' _ _ _⟩
  · exact ⟨k,hk,by rw [iterate_derivative_eq_zero (lt_of_not_ge lt),map_zero]⟩

theorem enrich_degree (hp : p ∈ enrich s) :
    p ∈ s ∨ ∃ q ∈ s, p.natDegree < q.natDegree ∨ p = 0 := by
  obtain ⟨q,hq,m⟩ := mem_biUnion.mp hp
  obtain ⟨k,hk,rfl⟩ := mem_image.mp m
  rcases k with _|k
  · exact .inl hq
  right
  refine ⟨q,hq,?_⟩
  by_cases lt : q.natDegree < k+1
  · exact .inr (iterate_derivative_eq_zero lt)
  · exact .inl ((natDegree_iterate_derivative q (k+1)).trans_lt (by omega))

theorem Same.between (h : Same (c-a) (b-c)) (e : Same a b ∨ b = 0) : Same a c := by
  have p := h.pos
  have n := h.neg
  rcases e with e|rfl
  · have l := e.pos
    have r := e.neg
    constructor <;> grind
  · constructor <;> grind

theorem change_sign (σ : R →+* ℝ) (p : R[X]) (ab : a < b) :
    ∃ c ∈ Ioo a b, Same (up σ b p-up σ a p) (up σ c (derivative p)) := by
  obtain ⟨c,m,h⟩ := mean_value σ p ab
  refine ⟨c,m,?_⟩
  have t := (Same.refl (up σ c (derivative p))).mul (Same.of_pos (sub_pos.mpr ab) one_pos)
  rwa [← h,mul_one] at t

theorem derivative_between (σ : R →+* ℝ) (p : R[X]) (ac : a < c) (cb : c < b)
    (fixed : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b,
      Same (up σ x (derivative p)) (up σ y (derivative p))) :
    Same (up σ c p-up σ a p) (up σ b p-up σ c p) := by
  obtain ⟨x,hx,sx⟩ := change_sign σ p ac
  obtain ⟨y,hy,sy⟩ := change_sign σ p cb
  exact sx.trans ((fixed x ⟨hx.1,hx.2.trans cb⟩ y ⟨ac.trans hy.1,hy.2⟩).trans sy.symm)

def WeakAt (s : Finset R[X]) (σ : R →+* ℝ) (a b : ℝ) : Prop :=
  ∀ p ∈ s, Same (up σ a p) (up σ b p) ∨ up σ b p = 0

theorem thom (closed : ClosedUnderDeriv s) (h : WeakAt s σ a b)
    (c : ℝ) (hc : a < c ∧ c < b ∨ b < c ∧ c < a) :
    Agrees s (up σ a) (up σ c) := by
  intro p hp
  induction p using WellFounded.induction
    (measure (fun p : R[X] => p.natDegree)).wf generalizing c with
  | h p ih =>
    by_cases zero : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero zero,up_C,up_C]
    have der (x : ℝ) (hx : a < x ∧ x < b ∨ b < x ∧ x < a) :=
      ih (derivative p) (natDegree_derivative_lt zero) x hx (closed p hp)
    rcases hc with ⟨l,r⟩|⟨l,r⟩
    · exact (derivative_between σ p l r (fun x hx y hy =>
        (der x (.inl hx)).symm.trans (der y (.inl hy)))).between (h p hp)
    · have e := derivative_between σ p l r (fun x hx y hy =>
        (der x (.inr hx)).symm.trans (der y (.inr hy)))
      have m := e.symm.negate
      rw [neg_sub,neg_sub] at m
      exact m.between (h p hp)

theorem convex_signs (closed : ClosedUnderDeriv s)
    (h : Agrees s (up σ a) (up σ b)) (hc : c ∈ Set.uIcc a b) :
    Agrees s (up σ a) (up σ c) := by
  by_cases l : c = a
  · subst c; exact .refl _ _
  by_cases r : c = b
  · subst c; exact h
  exact thom closed (fun p hp => .inl (h p hp)) c
    ((mem_uIcc.mp hc).imp (fun m => ⟨m.1.lt_of_ne (Ne.symm l),m.2.lt_of_ne r⟩)
      (fun m => ⟨m.1.lt_of_ne (Ne.symm r),m.2.lt_of_ne l⟩))

end Voronoi.RealAlgebra
