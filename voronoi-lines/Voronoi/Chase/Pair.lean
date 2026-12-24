import Voronoi.Chase.Append

/-!
# The end edges of arms whose lengths differ by one
-/

namespace Voronoi.Chase

open Finset Fast Compression
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T U W : Finset α}
variable {P Q : α → α → Prop} {a : Bool} {e f g x y z u v w : α}
variable {c : α → ℕ} {p q : Track α} {Z : Bool → ℕ → α → α}

/-- The two last steps change the endpoint of role a. For length zero
this means that the first step of the other arm changes that endpoint. -/
def Face (V : Bool → α → β) (S : Finset α) (P : α → α → Prop)
    (n : ℕ) (a : Bool) (f g : α) : Prop :=
  ∃ e d, Arm V S P e d n f ∧ Arm V S P e (!d) (n+1) g ∧ role d n = a

theorem Face.of_arms (l : Arm V S P e a n f) (r : Arm V S P e (!a) (n+1) g) :
    Face V S P n (role a n) f g := ⟨e,a,l,r,rfl⟩

theorem Face.left (d : Face V S P n a e f) : e ∈ S := by
  obtain ⟨_,_,u,_,_⟩ := d
  exact u.last

theorem Face.right (d : Face V S P n a e f) : f ∈ S := by
  obtain ⟨_,_,_,v,_⟩ := d
  exact v.last

theorem Face.mono (d : Face V S P n a e f) (sub : S ⊆ T) :
    Face V T P n a e f := by
  obtain ⟨_,_,u,v,rfl⟩ := d
  exact .of_arms (u.mono sub) (v.mono sub)

theorem Face.zero (d : Face V S P 0 a e f) : Move V S P a e f := by
  obtain ⟨z,b,u,v,rfl⟩ := d
  obtain ⟨x,l,w,t⟩ := v.prev
  rw [u.zero,←l.zero]
  exact ⟨l.last,v.last,w,t⟩

theorem Face.prev (d : Face V S P (n+1) a e f) :
    ∃ x y, Face V S P n (!a) x y ∧ Move V S P a x e ∧ Move V S P a y f := by
  obtain ⟨z,b,u,v,rfl⟩ := d
  obtain ⟨x,t,h,l⟩ := u.prev
  obtain ⟨y,s,k,m⟩ := v.prev
  rw [toggle]
  rw [toggle,opposite,Bool.not_not] at k
  exact ⟨x,y,by simpa using Face.of_arms t s,⟨t.last,u.last,by simpa using h,l⟩,
    s.last,v.last,by simpa using k,m⟩

end
end Voronoi.Chase
