import Voronoi.Orders.Colors

/-!
# Replacing winning labels by copies
-/

namespace Voronoi.Copies

open Finset Exponent Exponent.Count Nearest Budget Orders Timeline
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype β]
variable {F G : α → α → Prop} {M N : Finset (Finset α)} {p : β → α} {v : α → α → β}
variable {a b k n q m D L : ℕ}

variable [LinearOrder β] {f : Finset α → Finset β} {H : Finset (Finset β)} {E : Finset (β × β)}

/-- The names of the two ends of a pair are independent of its mark.
The linear order on names is required to respect the original label order
only within a mark. -/
structure Names (M : Finset (Finset α)) (p : β → α) (v : α → α → β)
    (f : Finset α → Finset β) : Prop where
  back : ∀ i ∈ M, (f i).image p = i
  size : ∀ i ∈ M, (f i).card = i.card
  pair : ∀ i ∈ M, ∀ e ∈ two (f i), Prod.map p p e ∈ two i ∧
    v (p e.1) (p e.2) = e.1 ∧ v (p e.2) (p e.1) = e.2

omit [Fintype α] [Fintype β]

namespace Names

variable (h : Names M p v f)
include h

theorem sub (s : N ⊆ M) : Names N p v f :=
  ⟨fun _ m => h.back _ (s m),fun _ m => h.size _ (s m),fun _ m => h.pair _ (s m)⟩

theorem inj : Set.InjOn f (M : Set (Finset α)) := by
  intro i hi j hj e
  exact (h.back _ hi).symm.trans ((congrArg (image p) e).trans (h.back _ hj))

theorem inv {i} (m : i ∈ M.image f) : i.image p ∈ M ∧ f (i.image p) = i := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp m
  rw [h.back j hj]
  exact ⟨hj,rfl⟩

theorem ends {i e} (m : i ∈ M.image f) (z : e ∈ two i) :
    Prod.map p p e ∈ two (i.image p) ∧ v (p e.1) (p e.2) = e.1 ∧ v (p e.2) (p e.1) = e.2 :=
  h.pair _ (h.inv m).1 e (by rw [(h.inv m).2]; exact z)

theorem used {e} (m : e ∈ Count.support (M.image f)) :
    Prod.map p p e ∈ Count.support M ∧ v (p e.1) (p e.2) = e.1 ∧ v (p e.2) (p e.1) = e.2 := by
  obtain ⟨i,l,a⟩ := mem_biUnion.mp m
  obtain ⟨b,t⟩ := h.ends l a
  exact ⟨mem_biUnion.mpr ⟨_,(h.inv l).1,b⟩,t⟩

theorem supported : (Count.support (M.image f)).card ≤ (Count.support M).card := by
  let w := Prod.map p p
  have inv : Set.InjOn w (Count.support (M.image f) : Set (β × β)) := by
    intro x hx y hy d
    have e : p x.1 = p y.1 := congrArg Prod.fst d
    have l : p x.2 = p y.2 := congrArg Prod.snd d
    exact Prod.ext ((h.used hx).2.1.symm.trans (by rw [e,l]; exact (h.used hy).2.1))
      ((h.used hx).2.2.symm.trans (by rw [e,l]; exact (h.used hy).2.2))
  rw [← card_image_of_injOn inv]
  exact card_le_card (image_subset_iff.mpr fun _ m => (h.used m).1)

end Names

end
end Voronoi.Copies
