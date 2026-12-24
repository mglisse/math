import Voronoi.Lookup.Views

/-!
# Closed intervals ending at the last use of a key
-/

namespace Voronoi.Deadline

open Finset Timeline Endpoint Joint Menu Tickets Lookup
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {last : ι → ι} {color : ι → κ}

/-- The first port is short. The second port has just one
room on the marks using it, at any cutoff. -/
structure Schedule (f : Family u α β) (last : ι → ι) : Prop where
  endpt : ∀ i, vertex f false (last i) = vertex f false i
  linked : ∀ i, f.Linked (vertex f false i) i (last i)
  far : ∀ i j, vertex f true i = vertex f true j → u i ≤ u j →
    f.Linked (vertex f true i) i j

def Agrees (f : Family u α β) (last : ι → ι) (color : ι → κ) :=
  ∀ ⦃i j⦄, f.row i = f.row j → u i ≤ u j → u j ≤ u (last i) → color i = color j

variable [Fintype ι]

abbrev Date (u : ι → ℕ) := ↥(univ.image u)

def day (u : ι → ℕ) (i : ι) : Date u := ⟨u i,mem_image_of_mem _ (mem_univ i)⟩

theorem day_le : day u i ≤ day u j ↔ u i ≤ u j := Iff.rfl
theorem day_lt : day u i < day u j ↔ u i < u j := Iff.rfl

def Inside (P : α → Finset (Date u)) (x : α) (i j : ι) :=
  ∃ t ∈ P x, day u i ≤ t ∧ t ≤ day u j

def Hit (f : Family u α β) (last : ι → ι) (P : α → Finset (Date u)) (i : ι) :=
  Inside P (vertex f true i) i (last i)

structure Separate (f : Family u α β) (last : ι → ι)
    (A : β → Finset ι) (P : α → Finset (Date u)) : Prop where
  row : ∀ e, ∀ i ∈ A e, f.row i = e
  unique : ∀ e, Set.InjOn u ↑(A e)
  stop : ∀ e, ∀ i ∈ A e, ∀ j ∈ A e, u i < u j → u (last i) < u j
  event : ∀ e, ∀ i ∈ A e, ∀ j ∈ A e, u i < u j → Inside P (f.port e).2 i j

end
end Voronoi.Deadline
