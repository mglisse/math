import Voronoi.Schedules.Input
import Mathlib.Algebra.Group.Pi.Basic

/-!
# One letter per old right vertex
-/

namespace Voronoi.Schedules

open Finset
open scoped Classical
noncomputable section

variable {A F : Type} {m i j t : ℕ}
variable {p : Plan A F m}

abbrev Words (A F : Type) := A × F → A

abbrev Next (A F : Type) := F × Words A F

abbrev Copy (A F : Type) := A × Next A F

def base (x : Copy A F) : A × F := (x.1,x.2.1)

def word (x : Copy A F) : Words A F := x.2.2

theorem equal_copy {x y : Copy A F} (b : base x = base y) (a : word x = word y) : x = y :=
  Prod.ext (congrArg (Prod.fst (β:=F)) b) (Prod.ext (congrArg (Prod.snd (α:=A)) b) a)

variable [AddCommGroup A]

def offset (v : A × F) (a : A) : Words A F := fun z => if z = v then a else 0

def Plan.lift (p : Plan A F m) (a b : A) : Equiv.Perm (Next A F) where
  toFun x := (p.link a b x.1,x.2 + offset (b,x.1) a)
  invFun y := ((p.link a b).symm y.1,y.2 - offset (b,(p.link a b).symm y.1) a)
  left_inv x := by simp
  right_inv y := by simp

variable {u v w : Copy A F}

theorem project (h : mates p.lift u v) : mates p.link (base u) (base v) :=
  congrArg Prod.fst h

theorem change_word (h : mates p.lift u v) : word u = word v + offset (base v) u.1 :=
  congrArg Prod.snd h.symm

theorem change_here (h : mates p.lift u v) : word u (base v) = word v (base v) + u.1 := by
  rw [change_word h]
  simp [offset]

theorem same_elsewhere (h : mates p.lift u v) {z : A × F} (n : z ≠ base v) :
    word u z = word v z := by
  rw [change_word h]
  simp [offset,n]

end
end Voronoi.Schedules
