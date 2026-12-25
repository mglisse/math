import Voronoi.AffineStars.Flip

/-!
# One observing edge for each vertex
-/

namespace Voronoi.AffineStars

open Finset Fast Reach OffsetOrder OffsetWalks Slopes MiddleLayers
open WeakOrder (Sketch)
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}

def center (E : Finset (α × α)) (a : Bool) (x : α × α) :=
  if h : ∃ y ∈ E, ends a y = ends a x then h.choose else x

theorem center_mem (a : Bool) (m : x ∈ E) :
    center E a x ∈ E ∧ ends a (center E a x) = ends a x := by
  have h : ∃ y ∈ E, ends a y = ends a x := ⟨x,m,rfl⟩
  rw [center,dif_pos h]
  exact h.choose_spec

theorem center_eq (m : x ∈ E) (s : ends a x = ends a y) :
    center E a x = center E a y := by
  have h : ∃ z ∈ E, ends a z = ends a y := ⟨x,m,s⟩
  unfold center
  rw [s,dif_pos h,dif_pos h]

theorem center_step (a : Bool) (m : x ∈ E) : Steps E x 1 (center E a x) :=
  .next (.start m) (.at_end (center_mem a m).2.symm) (center_mem a m).1

end
end Voronoi.AffineStars
