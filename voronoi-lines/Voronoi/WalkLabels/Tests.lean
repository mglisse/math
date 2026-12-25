import Voronoi.WalkLabels.Face

/-!
# Reading the larger gap at all its samples
-/

namespace Voronoi.WalkLabels

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash OffsetWalks WalkCharts Slopes
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}
variable {c : α × α → α × α → ℕ}
variable {p : α × α → Slopes.Form} {t : α × α → ℝ}

theorem before {b : Bool} {v w : View} (c : Compare b v w)
    (x : v.center ∈ v.samples) (y : w.center ∈ w.samples)
    (u : v.center ∈ w.samples ∧ w.center ∈ v.samples) :
    if b then Before v w else Before w v := by
  cases b
  · exact ⟨x,u.2,fun j h => (c j (mem_union_left _ h)).2.1,
      fun j h => (c j (mem_union_left _ h)).2.2⟩
  exact ⟨y,u.1,fun j h => (c j (mem_union_right _ h)).1,
    fun j h => (c j (mem_union_right _ h)).2.2⟩

theorem self_mem (d : Test V E S P Z A c k M) (l : e ∈ S) (a : Bool) :
    (view E k A p t Z a e).center ∈ (view E k A p t Z a e).samples :=
  mem_image_of_mem t (own k d.split d.selected l a)

end
end Voronoi.WalkLabels
