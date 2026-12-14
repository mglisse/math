import Voronoi.RealAlgebra.Raise

/-!
# Elimination of one existential real variable

Induct on the degree and then on the number of polynomials of that
degree. The projection signs work simultaneously for all assignments
of the parameters to real values.
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

noncomputable def lower (s : Finset R[X]) (p : R[X]) :=
  enrich (insert (derivative p) (s.erase p))

theorem lower_degree (hp : p.natDegree = n+1)
    (bound : ∀ q ∈ s, q.natDegree ≤ n+1) (hq : q ∈ lower s p) :
    q.natDegree < n+1 ∨ q ∈ s.erase p := by
  have sm : (derivative p).natDegree < n+1 :=
    (natDegree_derivative_lt (by omega : p.natDegree ≠ 0)).trans_eq hp
  rcases enrich_degree hq with h|⟨r,k,l|e⟩
  · rcases Finset.mem_insert.mp h with rfl|m
    · exact .inl sm
    · exact .inr m
  · left
    rcases Finset.mem_insert.mp k with rfl|m
    · exact l.trans sm
    · exact l.trans_le (bound _ (Finset.mem_erase.mp m).2)
  · exact .inl (by rw [e,natDegree_zero]; omega)

noncomputable def top (n : ℕ) (s : Finset R[X]) :=
  s.filter fun q => q.natDegree = n

theorem project_fewer (hp : p ∈ s) (deg : p.natDegree = n+1)
    (bound : ∀ q ∈ s, q.natDegree ≤ n+1) :
    ∃ U : Finset R[X], (∀ q ∈ U, q.natDegree ≤ n+1) ∧
      (top (n+1) U).card < (top (n+1) s).card ∧ (Projects U → Projects s) := by
  have large (q) (m : q ∈ lower s p) := lower_degree deg bound m
  have le (q) (m : q ∈ lower s p) : q.natDegree ≤ n+1 :=
    (large _ m).elim (fun h => h.le) fun e => bound _ (Finset.mem_erase.mp e).2
  have deriv : derivative p ∈ lower s p :=
    enrich_contains _ (Finset.mem_insert_self _ _)
  obtain ⟨U,small,test⟩ := add_tests p (enrich_closed _) deriv le
  refine ⟨lower s p ∪ U,fun q h =>
    (Finset.mem_union.mp h).elim (le q) (fun x => (small _ x).le),?_,?_⟩
  · have old (q) (h : q ∈ top (n+1) (lower s p ∪ U)) : q ∈ s.erase p := by
      obtain ⟨m,e⟩ := mem_filter.mp h
      rcases Finset.mem_union.mp m with l|u
      · exact (large q l).resolve_left (not_lt.mpr e.ge)
      · exact (e.not_lt (small q u)).elim
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨p,mem_filter.mpr ⟨hp,deg⟩,
      fun h => (Finset.notMem_erase _ _) (old _ h)⟩
    exact fun q h => mem_filter.mpr ⟨(Finset.mem_erase.mp (old q h)).2,(mem_filter.mp h).2⟩
  intro h
  apply (test h).subset
  intro q hq
  by_cases e : q = p
  · exact Finset.mem_insert.mpr (.inl e)
  · exact Finset.mem_insert_of_mem (enrich_contains _ (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨e,hq⟩)))

theorem project_degree (n) (s : Finset R[X]) (bound : ∀ p ∈ s, p.natDegree ≤ n) :
    Projects s := by
  induction n generalizing s with
  | zero =>
    refine ⟨data s,?_⟩
    intro σ τ h x
    refine ⟨x,?_⟩
    intro p hp
    exact (info h hp).1.constant
      (Nat.eq_zero_of_le_zero (natDegree_map_le.trans (bound p hp))) _ _
  | succ n lower =>
    induction s using WellFounded.induction
        (measure (fun s : Finset R[X] => (top (n+1) s).card)).wf with
    | h s ih =>
      by_cases ex : ∃ p ∈ s, p.natDegree = n+1
      · obtain ⟨p,hp,e⟩ := ex
        obtain ⟨U,b,l,f⟩ := project_fewer hp e bound
        exact f (ih U l b)
      · apply lower
        intro p hp
        exact Nat.le_of_lt_succ ((bound p hp).lt_of_ne (fun e => ex ⟨_,hp,e⟩))

theorem projection (s : Finset R[X]) : Projects s :=
  project_degree (s.sup Polynomial.natDegree) s (fun _ h => Finset.le_sup h)

end Voronoi.RealAlgebra
