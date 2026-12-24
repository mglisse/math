import Voronoi.Deadline.Price

/-!
# One mark of each color touched by a price event
-/

namespace Voronoi.Deadline

open Finset Timeline Endpoint Joint Menu Tickets Lookup
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {last : ι → ι} {color : ι → κ}

variable [Fintype ι]
variable {P : α → Finset (Date u)} {A : β → Finset ι}

theorem distinct (s : Schedule f last) (g : Agrees f last color)
    (sub : ∀ e, A e ⊆ touched f last P e)
    (one : ∀ e, Set.InjOn color ↑(A e)) : Separate f last A P := by
  have row (e) (i) (m : i ∈ A e) : f.row i = e := (mem_filter.mp (sub e m)).2.1
  have stop (e) (i) (m : i ∈ A e) (j) (n : j ∈ A e) (l : u i < u j) :
      u (last i) < u j := by
    by_contra! h
    have r := one e m n (g ((row _ _ m).trans (row _ _ n).symm) l.le h)
    exact l.ne (congrArg u r)
  refine ⟨row,?_,stop,?_⟩
  · intro e i m j n h
    exact one e m n (g ((row _ _ m).trans (row _ _ n).symm) h.le
      (h.ge.trans (s.linked i).1))
  · intro e i m j n l
    obtain ⟨t,z,x,y⟩ := (mem_filter.mp (sub e m)).2.2
    rw [vertex,row e i m] at z
    exact ⟨t,z,x,y.trans (stop e i m j n l).le⟩

variable [Fintype α] [Fintype β]

theorem flag_cost (s : Schedule f last) (g : Agrees f last color)
    (p : Budget f last L M)
    (P : α → Finset (Date u)) :
    weight (flags f last color P) ≤ bill L M (weight P) := by
  choose A sub one eq size using fun e => lift (touched f last P e) color _ (Subset.refl _)
  rw [show weight (flags f last color P) = weight A from
    sum_congr rfl fun e _ => (size e).symm]
  exact p (distinct s g sub one)

end
end Voronoi.Deadline
