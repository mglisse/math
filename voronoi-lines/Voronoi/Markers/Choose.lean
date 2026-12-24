import Voronoi.Beacons.Intermediate

/-!
# The first two and last occupied bands
-/

namespace Voronoi.Markers

open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type} {T U : Finset ι} {r : ι → ℤ} {l : ι → ℝ} {a b : ι} {s : ℤ}

/-- At each upper end keep a maximum of the length. At the two
lower ends keep minima of the length. -/
structure Picks (T : Finset ι) (r : ι → ℤ) (l : ι → ℝ) (U : Finset ι) : Prop where
  sub : U ⊆ T
  cost : U.card ≤ 3
  up : ∀ a ∈ T, ∃ b ∈ U, (∀ c ∈ T, r c ≤ r b) ∧ (r a = r b → l a ≤ l b)
  down : ∀ a ∈ T, ∀ s < r a, (∀ c ∈ T, s ≤ r c) →
    ∃ b ∈ U, s < r b ∧ r b ≤ r a ∧ (r a = r b → l b ≤ l a)

theorem low (h : T.Nonempty) (r : ι → ℤ) (l : ι → ℝ) :
    ∃ i ∈ T, ∀ j ∈ T, r i ≤ r j ∧ (r j = r i → l i ≤ l j) := by
  obtain ⟨i,m,v⟩ := T.exists_min_image r h
  obtain ⟨j,u,w⟩ := (T.filter fun a => r a = r i).exists_min_image l
    ⟨i,mem_filter.mpr ⟨m,rfl⟩⟩
  obtain ⟨b,e⟩ := mem_filter.mp u
  refine ⟨_,b,fun k d => ⟨e.le.trans (v _ d),fun g => ?_⟩⟩
  exact w _ (mem_filter.mpr ⟨d,g.trans e⟩)

theorem pick (T : Finset ι) (r : ι → ℤ) (l : ι → ℝ) : ∃ U, Picks T r l U := by
  rcases T.eq_empty_or_nonempty with rfl|u
  · exact ⟨∅,by constructor <;> simp⟩
  obtain ⟨i,hi,first⟩ := low u r l
  obtain ⟨j,hj,last⟩ := low u (fun k => -r k) (fun k => -l k)
  simp only [neg_le_neg_iff,neg_inj] at last
  obtain ⟨k,hk,next⟩ : ∃ k ∈ T, ∀ a ∈ T, r i < r a →
      r i < r k ∧ r k ≤ r a ∧ (r a = r k → l k ≤ l a) := by
    let V := T.filter fun a => r i < r a
    by_cases h : V.Nonempty
    · obtain ⟨k,b,w⟩ := low h r l
      exact ⟨k,(mem_filter.mp b).1,fun a e d => ⟨(mem_filter.mp b).2,
        w _ (mem_filter.mpr ⟨e,d⟩)⟩⟩
    exact ⟨i,hi,fun a e d => False.elim (h ⟨a,mem_filter.mpr ⟨e,d⟩⟩)⟩
  refine ⟨{i,j,k},?_,?_,?_,?_⟩
  · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hi (And.intro hj hk)
  · have a := card_insert_le i {j,k}
    have b := card_insert_le j {k}
    rw [card_singleton] at b
    omega
  · exact fun a e => ⟨j,by simp,fun c d => (last c d).1,(last a e).2⟩
  intro a e s d t
  rcases (t i hi).eq_or_lt with g|g
  · subst s
    exact ⟨k,by simp,next _ e d⟩
  exact ⟨i,by simp,g,first _ e⟩

end
end Voronoi.Markers
