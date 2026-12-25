import Voronoi.WeakOrder.Steps

/-!
# Pairs at equal depths along two increasing arms
-/

namespace Voronoi.WeakOrder

open Fast Compression Finset Log Log.Cut Log.Cut.Overlap Reach
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {a τ : Bool} {e f g x y z : α} {v w : α → β} {o : Sketch β h}

theorem together (d : Order o (V false) (V true) S T τ)
    (u : Arm V S (ascend (length o V)) e a n f)
    (v : Arm V S (ascend (length o V)) e (!a) n g) :
    Meeting o V T (role a n) f g := by
  induction n generalizing f g with
  | zero =>
    rw [u.zero,v.zero]
    unfold Meeting
    split <;> exact d.initial u.root
  | succ n ih =>
    obtain ⟨x,b,l,p⟩ := u.prev
    obtain ⟨y,c,r,q⟩ := v.prev
    rw [toggle]
    rw [opposite] at r
    exact advance d (ih b c) ⟨b.last,u.last,by simpa using l,p⟩ ⟨c.last,v.last,r,q⟩

end
end Voronoi.WeakOrder
