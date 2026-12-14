import Voronoi.RealAlgebra.Strip

/-!
# The projection step for one more polynomial

The old tests are closed under differentiation and contain the
derivative of the new polynomial. Lower degree remainder tests
handle every endpoint.
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

def Lifts (s : Finset R[X]) (σ τ : R →+* ℝ) : Prop :=
  ∀ x : ℝ, ∃ y : ℝ, Agrees s (up σ x) (up τ y)

def Projects (s : Finset R[X]) : Prop :=
  ∃ T : Finset R, ∀ ⦃σ τ : R →+* ℝ⦄, Agrees T σ τ → Lifts s σ τ

theorem Projects.subset (f : Projects s) (sub : t ⊆ s) : Projects t := by
  obtain ⟨U,h⟩ := f
  refine ⟨U,?_⟩
  intro σ τ g x
  obtain ⟨y,e⟩ := h g x
  exact ⟨y,e.mono sub⟩

theorem Agrees.add [DecidableEq R] {U : Finset R} {p : R} (e : Agrees U σ τ) (h : Same (σ p) (τ p)) :
    Agrees (insert p U) σ τ := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl|m
  · exact h
  · exact e _ m

theorem lift_insert (closed : ClosedUnderDeriv s) (hd : derivative p ∈ s)
    (coef : Agrees (data (insert p s)) σ τ) (h : Lifts s σ τ)
    (roots : ∀ a ∈ zeros s σ, ∃ b, Agrees (insert p s) (up σ a) (up τ b)) :
    Lifts (insert p s) σ τ := by
  intro x
  by_cases root : x ∈ zeros s σ
  · exact roots _ root
  obtain ⟨y,e⟩ := h x
  by_cases flat : (derivative p).map σ = 0
  · have deg := natDegree_eq_zero_of_derivative_eq_zero
      (show derivative (p.map σ) = 0 by rw [derivative_map,flat])
    exact ⟨y,e.add ((info coef (Finset.mem_insert_self _ _)).1.constant deg _ _)⟩
  obtain ⟨B,l,r,top,bot⟩ := end_signs coef x
  obtain ⟨a,b,ax,xb,left,right,clear⟩ := stops root l r
  have move (t) (d : Agrees (insert p s) (up σ t) (up τ t)) (z)
      (g : z = t ∨ z ∈ zeros s σ) :
      ∃ w, Agrees (insert p s) (up σ z) (up τ w) := by
    rcases g with rfl|m
    · exact ⟨_,d⟩
    · exact roots _ m
  obtain ⟨u,i⟩ := move _ bot _ left
  obtain ⟨v,j⟩ := move _ top _ right
  obtain ⟨w,k,y⟩ := strip closed hd flat e ax xb clear
    (i.mono (Finset.subset_insert _ _)) (j.mono (Finset.subset_insert _ _))
    (i _ (Finset.mem_insert_self _ _)) (j _ (Finset.mem_insert_self _ _))
  exact ⟨w,k.add y⟩

theorem add_tests (p : R[X]) (closed : ClosedUnderDeriv s) (hd : derivative p ∈ s)
    (bound : ∀ q ∈ s, q.natDegree ≤ n) :
    ∃ t : Finset R[X], (∀ q ∈ t, q.natDegree < n) ∧
      (Projects (s ∪ t) → Projects (insert p s)) := by
  choose U deg test using remainders p
  refine ⟨s.biUnion U,?_,?_⟩
  · intro r hr
    obtain ⟨q,hq,m⟩ := Finset.mem_biUnion.mp hr
    exact (deg q _ m).trans_le (bound q hq)
  rintro ⟨T,proj⟩
  refine ⟨data (insert p s) ∪ T,?_⟩
  intro σ τ h
  have step := proj h.right
  refine lift_insert closed hd h.left (fun x => ?_) ?_
  · obtain ⟨y,g⟩ := step x
    exact ⟨y,g.left⟩
  intro x hx
  obtain ⟨q,hq,nz,root⟩ := mem_zeros.mp hx
  obtain ⟨y,e⟩ := step x
  have c := (info h.left (Finset.mem_insert_of_mem hq)).1
  have more : Agrees (U q) (up σ x) (up τ y) :=
    e.right.mono fun _ hr => Finset.mem_biUnion.mpr ⟨q,hq,hr⟩
  exact ⟨y,e.left.add (test q c nz root ((e.left q hq).zero.mp root) more)⟩

end Voronoi.RealAlgebra
