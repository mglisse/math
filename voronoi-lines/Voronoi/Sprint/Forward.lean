import Voronoi.Sprint.Gaps

/-!
# One extra step on the longer arm when the widths grow
-/

namespace Voronoi.Sprint

open Finset Fast Compression Chase
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T U W : Finset α}
variable {P Q : α → α → Prop} {a : Bool} {e f g x y z u v w : α}
variable {c : α → ℕ} {p q : Track α} {Z : Bool → ℕ → α → α}
variable {C : Stamp h}

/-- For lengths n+1 and n+2 the ends e and f have the same role.
Continue f to g and step back twice from f, to y and then z. -/
theorem forward (d : Frame V S T P p h M C) (o : Outer p T a (i+1))
    (l : i+3 ≤ h) (r : Along V S P p h M k)
    (w : Face V T P (n+1) a e f) (t : n+1 ≤ k) (b : Move V T P (!a) f g) :
    score h p a (i+1) e < score h p a (i+1) f := by
  let s := d.support.1
  obtain ⟨x,y,j,m,u⟩ := w.prev
  obtain ⟨z,v,low⟩ := (show Along V T P p h M k from
    ⟨r.localRules.sub s,fun _ _ _ _ a => r.align (a.mono s),
      fun _ _ _ _ _ a c => r.bend (a.mono s) (move_mono c s)⟩).inner j
        (by omega) (show i+1 ≤ h by omega)
  have top := r.bend (w.mono s) (move_mono b s) t (i+1) (by omega)
  refine d.gaps o (by omega) w.left b.new u.old top ?_ ?_ ?_ (d.neighbor o l u)
  · have x := o w.right
    rw [high,Bool.not_not] at x
    rw [← d.keep b (by omega),d.same u.old u.new u.keep (by omega)]
    exact x.le
  · have x' := o v.old
    rw [high,Bool.not_not] at x'
    rw [← d.keep v (by omega),← d.same m.old m.new m.keep (by omega)]
    exact x'.le.trans (low.trans (d.rules.grow (s m.old) (!a) (i+1) (by omega)).le)
  · rw [d.matching b (by omega)]
    exact (d.interval o (by omega) b.new).1

end
end Voronoi.Sprint
