import Voronoi.NamedGrid.Vertices

/-!
# The reference times and annuli are unchanged
-/

namespace Voronoi.NamedGrid

open Finset Exponent Exponent.Count Endpoint LocalGrid
open scoped Classical
noncomputable section

variable {α β κ ι Z : Type}
variable {π₀ : κ → α} {v : α → α → κ}
variable {z y : Name κ ι} {a : Bool} {E : Finset (Name κ ι)}
variable {f : Z → Name κ ι} {V : Bool → Z → β} {L b : ℕ}
variable {Y : Type} [MetricSpace Y] {p : α → ι → Y} {A : α × α → Finset ι}
variable {A₀ : κ × κ → Finset ι} {K G : ℝ} {R : Annuli b G}

structure Domain (π₀ : κ → α) (v : α → α → κ) (A₀ : κ × κ → Finset ι)
    (A : α × α → Finset ι) : Prop where
  le : ∀ e, A₀ e ⊆ A (Prod.map π₀ π₀ e)
  ok : ∀ e, (A₀ e).Nonempty → Valid π₀ v e

variable [Nonempty ι]

theorem length (p : α → ι → Y) (π₀ : κ → α) (z : Name κ ι) (i : ι) (a : Bool) :
    lengthAt p (down π₀ z) i a = lengthAt (p ∘ π₀) z i a := by
  cases a <;> rfl

theorem Domain.project (d : Domain π₀ v A₀ A)
    (w : Witnessed (p ∘ π₀) A₀ R z) : Witnessed p A R (down π₀ z) := by
  obtain ⟨i,m,l⟩ := w.1
  refine ⟨⟨i,d.le _ m,fun a => (length _ _ _ _ a).le.trans (l a)⟩,?_⟩
  intro j
  obtain ⟨r,h,u⟩ := w.2 j
  exact ⟨r,d.le _ h,fun a => by rw [length]; exact u a⟩

theorem Domain.valid (d : Domain π₀ v A₀ A)
    (w : Witnessed (p ∘ π₀) A₀ R z) : Valid π₀ v (labels z) := by
  obtain ⟨i,m,_⟩ := w.1
  exact d.ok _ ⟨i,m⟩

end
end Voronoi.NamedGrid
