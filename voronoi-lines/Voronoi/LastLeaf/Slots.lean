import Voronoi.LastLeaf.Layout

/-!
# Relabel the far slots by consecutive integers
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

/-- At the public slots only the row and its two ports matter.
Selection takes place in the original forest. -/
def shell (f : Family u α β) (y : ι → ℕ) : Family y α β where
  tree _ := ⟨fun _ _ => Classical.arbitrary ι,by intros; rfl⟩
  row := f.row
  port := f.port
  path := by intros; rfl

omit [Fintype ι] [LinearOrder ι] in
theorem schedule (f : Family u α β) (y : ι → ℕ) : Schedule (shell f y) id :=
  ⟨fun _ => rfl,fun _ => ⟨le_rfl,rfl⟩,fun _ _ _ l => ⟨l,rfl⟩⟩

theorem Layout.inj (o : Layout f y) (h : Separate (shell f y) id A P) (e) :
    Set.InjOn u ↑(A e) := by
  intro i m j n eq
  have x : f.row i = f.row j := (h.row e i m).trans (h.row e j n).symm
  exact h.unique e m n ((o.eq x).mp eq)

theorem Layout.agrees (o : Layout f y)
    (g : ∀ i j, f.row i = f.row j → u i = u j → color i = color j) :
    Agrees (shell f y) id color := by
  intro i j r p q
  exact g i j r ((o.eq r).mpr (p.antisymm q))

end
end Voronoi.LastLeaf
