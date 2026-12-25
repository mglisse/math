import Voronoi.OffsetOrder.Change

/-!
# Remembering three previous edges in the two arms
-/

namespace Voronoi.OffsetOrder

open Finset Fast
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {D : Ranges β}

/-- The first arm has just changed its row and the second its column.
The stored edges certify the interlacing at this level. -/
inductive Balanced (D : Ranges β) (S : Finset (β × β)) : β × β → β × β → Prop where
  | start {e} (m : e ∈ S) : Balanced D S e e
  | later {x y u v b d z : β} (yb : (y,b) ∈ S) (xd : (x,d) ∈ S)
      (ub : (u,b) ∈ S) (xz : (x,z) ∈ S) (vz : (v,z) ∈ S)
      (vu : Below D v u) (ux : Below D u x) (xy : Smaller D x y)
      (db : D.p d < D.p b) (dz : D.p d < D.p z) : Balanced D S (y,b) (x,d)

namespace Balanced

variable (p : Balanced D S (y,b) (x,d))
include p

theorem sizes : D.r x ≤ D.r y ∧ D.p d ≤ D.p b := by
  cases p with
  | start => exact ⟨le_rfl,le_rfl⟩
  | later _ _ _ _ _ _ _ xy db _ => exact ⟨xy.2.le,db.le⟩

theorem older : ∃ u, (u,b) ∈ S ∧ Below D u x := by
  cases p with
  | start t => exact ⟨_,t,.inl rfl⟩
  | later _ _ ub _ _ _ ux => exact ⟨_,ub,ux⟩

theorem rows (s : Tests D S) (wd : (w,d) ∈ S) (a : D.r x < D.r w) : Smaller D y w := by
  cases p with
  | start xd => exact s.row xd wd a
  | later yb xd ub xz vz vu ux xy db dz =>
    obtain ⟨_,⟨q⟩,i,j,k,l,m,n⟩ := s.six yb wd xd ub xz vz
    exact q.rows_grow i j k l m n vu ux xy (s.row xd wd a) db dz

theorem column (s : Tests D S) (yg : (y,g) ∈ S) (a : D.p g < D.p b) :
    D.p g < D.p d := by
  cases p with
  | start => exact a
  | later yb xd ub _ _ _ ux xy =>
    obtain ⟨_,⟨q⟩,i,j,k,l,_⟩ := s.six yb yg xd ub yb yb
    exact q.low i j k xy ((q.inside l).up ux) a

end Balanced

end
end Voronoi.OffsetOrder
