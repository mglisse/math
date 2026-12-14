import Voronoi.RealAlgebra.Samples

/-!
# A root of least specialized degree

On a derivative-closed list pick a nontrivial equation of least
degree at the point. Its derivative is nonzero there, even when
the original equation has a multiple root.
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

structure Pivot (s : Finset R[X]) (σ : R →+* ℝ) (x : ℝ) (p : R[X]) (smaller : Finset R[X]) : Prop where
  mem : p ∈ s
  root : up σ x p = 0
  sub : smaller ⊆ s
  closed : ClosedUnderDeriv smaller
  deriv : derivative p ∈ smaller
  regular : up σ x (derivative p) ≠ 0
  clean : ∀ q ∈ smaller, up σ x q = 0 → q.map σ = 0

theorem pivot (closed : ClosedUnderDeriv s) (hit : x ∈ zeros s σ) :
    ∃ (p : R[X]) (t : Finset R[X]), Pivot s σ x p t := by
  let V := s.filter fun q => q.map σ ≠ 0 ∧ up σ x q = 0
  obtain ⟨q,hq,e⟩ := mem_zeros.mp hit
  obtain ⟨p,hp,best⟩ := V.exists_min_image (fun p => (p.map σ).natDegree)
    ⟨q,mem_filter.mpr ⟨hq,e⟩⟩
  obtain ⟨m,nz,r⟩ := mem_filter.mp hp
  have pos := degree_positive nz r
  let t := s.filter fun q => (q.map σ).natDegree < (p.map σ).natDegree
  have d : derivative p ∈ t := mem_filter.mpr ⟨closed _ m,by
    rw [← derivative_map]; exact natDegree_derivative_lt pos.ne'⟩
  have small (q) (h : q ∈ t) (z : up σ x q = 0) : q.map σ = 0 := by
    obtain ⟨m,lt⟩ := mem_filter.mp h
    exact of_not_not fun n => lt.not_ge (best _ (mem_filter.mpr ⟨m,n,z⟩))
  refine ⟨p,t,m,r,filter_subset _ _,?_,d,?_,small⟩
  · intro q h
    obtain ⟨m,lt⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨closed _ m,?_⟩
    rw [← derivative_map]
    exact (natDegree_derivative_le _).trans_lt ((Nat.sub_le _ _).trans_lt lt)
  · intro z
    have eq := small _ d z
    rw [← derivative_map] at eq
    exact pos.ne' (natDegree_eq_zero_of_derivative_eq_zero eq)

theorem signed_change (closed : ClosedUnderDeriv t) (der : derivative p ∈ t)
    (r : up σ x p = 0) (h : Agrees t (up σ x) (up σ u)) :
    Same (up σ u p) (up σ x (derivative p)*(u-x)) := by
  rcases lt_trichotomy x u with lt|rfl|gt
  · obtain ⟨c,m,g⟩ := mean_value σ p lt
    rw [r,sub_zero] at g
    rw [g]
    exact ((convex_signs closed h
      (Set.mem_uIcc.mpr (.inl ⟨m.1.le,m.2.le⟩))) _ der).symm.mul (.refl _)
  · rw [r,sub_self,mul_zero]
  · obtain ⟨c,m,g⟩ := mean_value σ p gt
    rw [r,zero_sub] at g
    have w := ((convex_signs closed h
      (Set.mem_uIcc.mpr (.inr ⟨m.1.le,m.2.le⟩))) _ der).symm.mul (.refl (x-u))
    rw [← g] at w
    have z := w.negate
    rwa [neg_neg,← mul_neg,neg_sub] at z

theorem Pivot.compare (g : Pivot s σ x p t)
    (w : Agrees s (up σ x) (up τ y)) (here : Agrees t (up σ x) (up σ u))
    (near : Agrees t (up σ u) (up τ u)) (value : Same (up σ u p) (up τ u p)) :
    Same (u-x) (u-y) := by
  have m := (w _ g.mem).zero.mp g.root
  have c := signed_change g.closed g.deriv g.root here
  have d := signed_change g.closed g.deriv m
    ((w.mono g.sub).symm.trans (here.trans near))
  exact (w _ (g.sub g.deriv)).cancel g.regular (c.symm.trans (value.trans d))

end Voronoi.RealAlgebra
