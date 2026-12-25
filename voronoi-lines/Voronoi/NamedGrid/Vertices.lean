import Voronoi.NamedGrid.Copies

/-!
# Projecting the tagged stars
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

variable [LinearOrder ι] [Fintype Z]

theorem projected (c : CopiesAt f V L) (ok : ∀ e, Valid π₀ v (labels (f e))) :
    CopiesAt (down π₀ ∘ f) V L := by
  refine ⟨?_,fun a x y h e => c.unique a x y h (unique (ok _) (ok _) e),?_⟩
  · intro a x y h
    simp only [Function.comp_apply,side_down,c.tags a x y h]
  intro a z
  have t := copies (π₀:=π₀) (v:=v) (c.stars a z) (by
    intro w m
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact ok x)
  rw [image_image] at t
  exact t

theorem synced (c : CopiesAt f V L) (ok : ∀ e, Valid π₀ v (labels (f e))) :
    StarSelect.Synced v V univ (labels ∘ (down π₀ ∘ f)) := by
  intro a x _ y _ h
  have r := c.tags a x y h
  rw [← recover (ok x),← recover (ok y),side_up,side_up] at r
  exact congrArg Prod.fst r

end
end Voronoi.NamedGrid
