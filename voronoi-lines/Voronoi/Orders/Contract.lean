import Voronoi.Orders.Lex

/-!
# Contracting a concatenation on an arbitrary time axis
-/

namespace Voronoi.Orders

open Finset Timeline Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable [LinearOrder κ] {M N : Finset (Finset α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {E : Finset (α × α)} {T : Finset ι}
variable {r g : Finset α → ℕ} {φ : Finset α → ι} {z : Finset α → κ}
variable {b c X Y Z D m n k a : ℕ}

variable {v : κ → Finset α → ℕ} {u : ι → κ}

omit [Fintype α] [LinearOrder α] in
theorem extend (a : M.Nonempty) (s : N ⊆ M) (o : Respects N (together M z v) φ) :
    ∃ u : ι → κ, Blocks univ (M.image z) u ∧ ∀ i ∈ N, u (φ i) = z i := by
  let L := M.image z
  have non : L.Nonempty := a.image _
  let m := L.min' non
  have hm : m ∈ L := min'_mem _ _
  let r (t : ι) := insert m ((N.filter fun i => φ i ≤ t).image z)
  have ne (t) : (r t).Nonempty := ⟨m,mem_insert_self _ _⟩
  let u := fun t => (r t).max' (ne t)
  have mem (t) : u t ∈ r t := max'_mem _ _
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · intro t _
    rcases mem_insert.mp (mem t) with e|h
    · exact e.symm ▸ hm
    · obtain ⟨i,f,e⟩ := mem_image.mp h
      exact mem_image.mpr ⟨i,s (mem_filter.mp f).1,e⟩
  · intro t _ w _ tw
    apply le_max'
    rcases mem_insert.mp (mem t) with e|h
    · exact mem_insert.mpr (.inl e)
    · obtain ⟨i,f,e⟩ := mem_image.mp h
      obtain ⟨hi,g⟩ := mem_filter.mp f
      exact mem_insert.mpr (.inr (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨hi,g.trans tw⟩,e⟩))
  · intro i hi
    apply le_antisymm
    · rcases mem_insert.mp (mem (φ i)) with e|h
      · exact e.trans_le (min'_le _ _ (mem_image_of_mem _ (s hi)))
      · obtain ⟨k,f,e⟩ := mem_image.mp h
        obtain ⟨hk,g⟩ := mem_filter.mp f
        exact e.symm.trans_le (le_of_not_gt fun q => (earlier s o hi hk q).not_ge g)
    · apply le_max' (r (φ i))
      exact mem_insert.mpr (.inr (mem_image_of_mem z (mem_filter.mpr ⟨hi,le_rfl⟩)))

section
omit [Fintype α] [Fintype ι]

theorem contracted (s : N ⊆ M) (a : ∀ e ∈ E, A e ⊆ contract φ (occurrences N) e)
    (eq : ∀ i ∈ N, u (φ i) = z i) :
    ∀ e ∈ E, contract u A e ⊆ contract z (occurrences M) e := by
  intro e he t ht
  obtain ⟨i,m,rfl⟩ := mem_image.mp ht
  obtain ⟨j,g,rfl⟩ := mem_image.mp (a e he m)
  obtain ⟨h,b⟩ := mem_occurrences.mp g
  rw [eq j h]
  exact mem_image_of_mem _ (mem_occurrences.mpr ⟨s h,b⟩)

theorem inside (a : ∀ e ∈ E, A e ⊆ contract φ (occurrences N) e)
    (eq : ∀ i ∈ N, u (φ i) = z i) (j : κ) :
    ∀ e ∈ present E A u j,
      withinBlock u j A e ⊆ contract φ (occurrences (piece N z j)) e := by
  intro e he t ht
  obtain ⟨m,r⟩ := mem_part.mp ht
  obtain ⟨i,g,rfl⟩ := mem_image.mp (a e (mem_filter.mp he).1 m)
  obtain ⟨h,b⟩ := mem_occurrences.mp g
  exact mem_image_of_mem _ (mem_occurrences.mpr
    ⟨mem_filter.mpr ⟨h,(eq i h).symm.trans r⟩,b⟩)

end

end
end Voronoi.Orders
