import Voronoi.Sprint.Frame

/-!
# The preceding gap is small even one step back on the path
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

theorem Frame.interval (v : Frame V S T Q p h M C) (o : Outer p T a i)
    (l : i+2 ≤ h) (m : e ∈ T) :
    64 * width p i e < span p a i e ∧ span p a i e < 3 * width p (i+1) e := by
  have t := v.stamps e (v.support.1 m)
  have w := v.rich.comparable v.up t v.rules (v.support.1 m) (o m) l
  exact ⟨(v.rich.fast v.up t l).trans w.1,w.2⟩

theorem Frame.ordered (v : Frame V S T Q p h M C) (o : Outer p T a (i+1))
    (l : i+3 ≤ h) (m : Move V T Q a e f) :
    score h p a (i+1) e < score h p a (i+1) f := by
  have b := v.rich.preceding (v.stamps _ (v.support.1 m.old)) (show i < h by omega) (o m.old)
  rw [Bool.not_not] at b
  exact v.rich.pair v.up v.rules v.stamps v.support m.old m.new m.keep m.bigger b l

theorem Frame.neighbor (v : Frame V S T Q p h M C) (o : Outer p T a (i+1))
    (l : i+3 ≤ h) (m : Move V T Q a e f) :
    64 * width p (i+1) e < span p a (i+1) f := by
  apply (v.interval o l m.old).1.trans
  have s := v.ordered o l m
  unfold score at s
  exact lt_of_not_ge (fun d => s.not_ge (Nat.add_le_add_right (Nat.log_mono_right d) _))

theorem Frame.matching (v : Frame V S T Q p h M C) (m : Move V T P (!a) e f)
    (l : i < h) : span p a i e = span p a i f := by
  exact span_same v.rules (v.support.1 m.old) (v.support.1 m.new) (by simpa using m.keep) l

end
end Voronoi.Sprint
