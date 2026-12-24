import Voronoi.Deadline.Cost

/-!
# Serving every start in a gap with one ticket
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

variable [Fintype α] [Fintype β]

theorem cover (s : Schedule f last) (p : Budget f last L M)
    (P : α → Finset (Date u)) :
    ∃ B : β → Finset (Date u), weight B ≤ bill L M (weight P) ∧
      (∀ e, ∀ t ∈ B e, t ∉ P (f.port e).2) ∧
      ∀ i, ¬Hit f last P i → ∃ j ∈ B (f.row i),
        day u i ∈ Rounding.window (P (vertex f true i)) j := by
  choose B sub sep _ serve using fun e => Rounding.maximal id id (vacant f last P e)
    (P (f.port e).2) (P (f.port e).2)
  simp only [image_id] at sep
  refine ⟨B,vacant_cost p sub sep,fun _ _ h => free s (sub _ h),?_⟩
  intro i h
  obtain ⟨j,l,q⟩ := serve _ _ (outside h)
  exact ⟨j,l,q.elim id id⟩

end
end Voronoi.Deadline
