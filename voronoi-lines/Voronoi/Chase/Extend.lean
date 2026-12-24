import Voronoi.Chase.Pair

/-!
# Extending a pair at both ends or twice on the shorter arm
-/

namespace Voronoi.Chase

open Finset Fast Compression
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T U W : Finset α}
variable {P Q : α → α → Prop} {a : Bool} {e f g x y z u v w : α}
variable {c : α → ℕ} {p q : Track α} {Z : Bool → ℕ → α → α}

theorem Face.step (d : Face V S P n a e f)
    (l : Move V S P (!a) e x) (r : Move V S P (!a) f y) :
    Face V S P (n+1) (!a) x y := by
  obtain ⟨z,b,u,v,rfl⟩ := d
  have t := one v (g:=y) (by rwa [toggle,opposite,Bool.not_not])
  rw [← toggle]
  exact .of_arms (one u l) t

theorem Face.pass (d : Face V S P n a e f)
    (l : Move V S P (!a) e x) (r : Move V S P a x y) :
    Face V S P (n+1) a f y := by
  obtain ⟨z,b,u,v,rfl⟩ := d
  have t := one (one u l) (g:=y) (by rwa [toggle,Bool.not_not])
  have s : Arm V S P z (!(!b)) (n+1+1) y := by simpa using t
  simpa only [toggle,opposite,Bool.not_not] using Face.of_arms v s

/-- The last edge of the long arm, one step before its endpoint. -/
theorem Face.inner (d : Face V S P n a e f) :
    ∃ x, Move V S P a x f ∧
      (x = e ∨ ∃ y m, m+1 = n ∧ Face V S P m a y e ∧ V a y = V a x) := by
  cases n with
  | zero => exact ⟨e,d.zero,.inl rfl⟩
  | succ n =>
    obtain ⟨z,b,u,v,rfl⟩ := d
    obtain ⟨x,l,h,t⟩ := v.prev
    obtain ⟨y,r,w,_⟩ := l.prev
    have q : Arm V S P z (!(!b)) (n+1) e := by simpa using u
    rw [toggle]
    rw [toggle,opposite,Bool.not_not] at h
    rw [opposite] at w
    exact ⟨x,⟨l.last,v.last,by simpa using h,t⟩,
      .inr ⟨y,n,rfl,by simpa only [opposite] using Face.of_arms r q,w⟩⟩

end
end Voronoi.Chase
