import Voronoi.RawArms.Overtake

/-!
# Strict containment for either choice of the longer arm
-/

namespace Voronoi.RawArms

open Finset Reach Fast Chase WeakOrder
open scoped Classical
noncomputable section

variable {α β γ : Type} {n m k h : ℕ} {S T E F : Finset α}
variable {V : Bool → α → β} {U : Bool → α → γ}
variable {P Q : α → α → Prop} {a τ : Bool} {e f g z : α} {v w : α → β} {o : Sketch β h}

theorem pass (d : Order o (V false) (V true) S T τ) (p : Meeting o V T a e f)
    (m : e ∈ S) (y : Move V S (ascend (length o V)) a f z) : Contains o V e z := by
  cases a
  · change WeakOrder.Pair o (V false) (V true) T f e at p
    have t := right p.reverse d.reverse m y.old y.new (show V true f = V true z from y.keep)
    rw [rev_span] at t
    obtain ⟨l,r⟩ := t y.bigger
    have q := o.rev_lt.mp r
    exact ⟨q.le,le_of_not_gt (fun b => l.not_gt (o.rev_lt.mpr b)),.inl q⟩
  have t := right (show WeakOrder.Pair o (V false) (V true) T e f from p)
    d m y.old y.new y.keep y.bigger
  exact ⟨t.1,t.2.le,.inr t.2⟩

theorem contain (d : Order o (V false) (V true) S T τ)
    (l : Face V S (ascend (length o V)) n a e f) : Contains o V e f := by
  obtain ⟨_,_,u,v,rfl⟩ := l
  obtain ⟨y,c,r,q⟩ := v.prev
  rw [opposite] at r
  exact pass d (together d u c) u.last ⟨c.last,v.last,r,q⟩

end
end Voronoi.RawArms
