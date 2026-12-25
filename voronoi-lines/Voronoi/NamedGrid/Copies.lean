import Voronoi.NamedGrid.Tag

/-!
# The number of partners does not increase when names are forgotten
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

theorem unique (p : Valid π₀ v (labels z)) (q : Valid π₀ v (labels y))
    (h : down π₀ z = down π₀ y) : z = y :=
  (recover p).symm.trans ((congrArg (up v) h).trans (recover q))

theorem copies [LinearOrder ι] (p : Endpoint.Copies E L) (ok : ∀ z ∈ E, Valid π₀ v (labels z)) :
    Endpoint.Copies (E.image (down π₀)) L := by
  intro a c h
  let t : Tag κ ι := (v (side a h) (side (!a) h),c.2)
  let r := (v h.1 h.2,v h.2 h.1)
  have f {z} (m : z ∈ E.image (down π₀)) : up v z ∈ E ∧ down π₀ (up v z) = z := by
    obtain ⟨y,l,rfl⟩ := mem_image.mp m
    rw [recover (ok _ l)]
    exact ⟨l,rfl⟩
  refine (card_le_card_of_injOn (up v) ?_ ?_).trans (p a t r)
  · intro z m
    obtain ⟨u,b,l⟩ := mem_filter.mp m
    refine mem_filter.mpr ⟨(f u).1,?_,?_⟩
    · rw [side_up,l,b]
    change (v (labels z).1 (labels z).2,v (labels z).2 (labels z).1) = r
    rw [l]
  intro z m y n h
  exact (f (mem_filter.mp m).1).2.symm.trans ((congrArg (down π₀) h).trans
    (f (mem_filter.mp n).1).2)

end
end Voronoi.NamedGrid
