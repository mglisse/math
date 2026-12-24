import Voronoi.Sprint.Forward

/-!
# Three extra steps on the shorter arm for reversed records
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

theorem backward (d : Frame V S T (rev P) p h M C) (o : Outer p T a (i+1))
    (l : i+3 ≤ h) (r : Against V S P p h M k)
    (w : Face V T P (n+1) a e f) (t : n+3 ≤ k)
    (b : Move V T P (!a) f g) (b₁ : Move V T P (!a) e u)
    (b₂ : Move V T P a u v) (b₃ : Move V T P (!a) v z) :
    score h p a (i+1) f < score h p a (i+1) e := by
  let s := d.support.1
  obtain ⟨x,y,j,m,u'⟩ := w.prev
  have a₁ : Move V T P (!(!a)) y f := by simpa using u'
  have top := r.bend (j.mono s) (move_mono a₁ s) (by omega) (i+1) (by omega)
  rw [Bool.not_not,d.keep b (show i+1+1 ≤ h by omega),
    d.same m.old m.new m.keep (by omega)] at top
  have low := r.align (((w.pass b₁ b₂).step b b₃).mono s) t (i+1) (by omega)
  have w' : Move V T (rev P) a v u := ⟨b₂.new,b₂.old,b₂.keep.symm,b₂.bigger⟩
  have f' := score_same d.rules (s b.old) (s b.new) (a:=a) (by simpa using b.keep)
    (show i+1 < h by omega)
  rw [f']
  refine d.gaps o (by omega) b.new w.left b₂.new top ?_ ?_ (d.interval o (by omega) w.left).1 ?_
  · have x := o b₁.new
    rw [high,Bool.not_not] at x
    rw [d.keep b₁ (by omega),←d.same b₂.old b₂.new b₂.keep (by omega)]
    exact x.le
  · have x := o b₃.new
    rw [high,Bool.not_not] at x
    rw [d.keep b₃ (by omega)]
    exact x.le.trans (low.trans (d.rules.grow (s b.new) (!a) (i+1) (by omega))).le
  · rw [d.matching b₁ (by omega)]
    exact d.neighbor o l w'

end
end Voronoi.Sprint
