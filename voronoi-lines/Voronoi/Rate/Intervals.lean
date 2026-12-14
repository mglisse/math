import Voronoi.RealAlgebra.Paths

/-!
# Two constraints determine the intersection on a fiber
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


theorem tight_one (P : I → ℝ → Prop)
    (chain : ∀ i j, (∀ y, P i y → P j y) ∨ ∀ y, P j y → P i y)
    (s : Finset I) (h : s.Nonempty) : ∃ i ∈ s, ∀ j ∈ s, ∀ y, P i y → P j y := by
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert i s _ ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨j,hj,b⟩ := ih ne
      rcases chain i j with u|u
      · refine ⟨i,mem_insert_self _ _,?_⟩
        intro k hk y hy
        rcases mem_insert.mp hk with rfl|m
        · exact hy
        · exact b k m y (u y hy)
      · refine ⟨j,mem_insert_of_mem hj,?_⟩
        intro k hk y hy
        rcases mem_insert.mp hk with rfl|m
        · exact u y hy
        · exact b k m y hy
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

theorem tight_pair [Fintype I] [Nonempty I] (P : I → ℝ → Prop) (x : ℝ)
    (segment : ∀ i y, P i y → ∀ z ∈ Set.uIcc x y, P i z) :
    ∃ i j, ∀ y, P i y → P j y → ∀ k, P k y := by
  let L (i) (y) := y ≤ x ∧ P i y
  let U (i) (y) := x ≤ y ∧ P i y
  have left (i j) : (∀ y, L i y → L j y) ∨ ∀ y, L j y → L i y := by
    by_cases h : ∀ y, L i y → L j y
    · exact .inl h
    push Not at h
    obtain ⟨y,⟨a,p⟩,q⟩ := h
    refine .inr ?_
    rintro z ⟨b,r⟩
    rcases le_total y z with l|l
    · exact ⟨b,segment i y p z (Set.mem_uIcc.mpr (.inr ⟨l,b⟩))⟩
    · exact False.elim (q ⟨a,segment j z r y (Set.mem_uIcc.mpr (.inr ⟨l,a⟩))⟩)
  have right (i j) : (∀ y, U i y → U j y) ∨ ∀ y, U j y → U i y := by
    by_cases h : ∀ y, U i y → U j y
    · exact .inl h
    push Not at h
    obtain ⟨y,⟨a,p⟩,q⟩ := h
    refine .inr ?_
    rintro z ⟨b,r⟩
    rcases le_total z y with l|l
    · exact ⟨b,segment i y p z (Set.mem_uIcc.mpr (.inl ⟨b,l⟩))⟩
    · exact False.elim (q ⟨a,segment j z r y (Set.mem_uIcc.mpr (.inl ⟨a,l⟩))⟩)
  obtain ⟨i,_,u⟩ := tight_one L left _ univ_nonempty
  obtain ⟨j,_,v⟩ := tight_one U right _ univ_nonempty
  refine ⟨i,j,?_⟩
  intro y p q k
  rcases le_total y x with l|l
  · exact (u k (mem_univ _) y ⟨l,p⟩).2
  · exact (v k (mem_univ _) y ⟨l,q⟩).2

/-- At each point, two specializations determine all the prescribed signs
on that vertical line. The two specializations may depend on the point. -/
theorem tight_signs [Fintype I] [Nonempty I] (s : Finset R[X])
    (σ : I → R →+* ℝ) (x : ℝ) :
    ∃ i j, ∀ y, Agrees (enrich s) (up (σ i) x) (up (σ i) y) →
      Agrees (enrich s) (up (σ j) x) (up (σ j) y) →
      ∀ k, Agrees (enrich s) (up (σ k) x) (up (σ k) y) :=
  tight_pair (fun i y => Agrees (enrich s) (up (σ i) x) (up (σ i) y)) x
    (fun _ _ h _ m => convex_signs (enrich_closed _) h m)

end Voronoi.Rate
