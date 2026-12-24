import Voronoi.LastLeaf.Slots

/-!
# One of the two short traversals separates the next choice
-/

namespace Voronoi.LastLeaf

open Finset Timeline Endpoint Joint Menu Tickets Lookup Deadline
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {last : ι → ι} {color : ι → κ}

variable {y : ι → ℕ} {far : α → Bool}
variable [Fintype ι] [LinearOrder ι]
variable {P : α → Finset (Date y)} {A : β → Finset ι}

variable [Nonempty ι]

theorem near (s : Escape f last) (h : Separate (shell f y) id A P) (o : Layout f y)
    (e : β) (i : ι) :
    ∃ a : Bool, Works f last A e i a ∨ i ∉ A e := by
  have row : ∀ i ∈ A e, f.row i = e := h.row e
  by_cases m : i ∈ A e
  case neg => exact ⟨false,.inr m⟩
  let S := (A e).filter fun j => u i < u j
  rcases S.eq_empty_or_nonempty with z|n
  · exact ⟨false,.inl fun j y t => (notMem_empty j
      (z ▸ (show j ∈ S from mem_filter.mpr ⟨y,t⟩))).elim⟩
  obtain ⟨j,l,p⟩ := exists_min_image S u n
  obtain ⟨mj,b⟩ := mem_filter.mp l
  obtain ⟨a,q⟩ := between s ((row i m).trans (row j mj).symm) b
  dsimp only [vertex] at q
  rw [row _ m] at q
  obtain ⟨k,km,l₁,l₂⟩ := q
  refine ⟨a,.inl ?_⟩
  intro w mw lt
  refine ⟨k,km,l₁,l₂.trans ?_⟩
  rcases (p w (mem_filter.mpr ⟨mw,lt⟩)).eq_or_lt with g|g
  · rw [o.inj h e mj mw g]
    exact le_rfl
  have z := f.increasing (fun _ => a) false
    ((row j mj).trans (row w mw).symm) g
  dsimp only at z
  rw [row _ mj] at z
  exact z.le

end
end Voronoi.LastLeaf
