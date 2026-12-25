import Voronoi.OffsetOrder.Intervals

/-!
# Ordering the two new rows even on different arms
-/

namespace Voronoi.OffsetOrder

open Finset Fast
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {D : Ranges β}

namespace Chart

variable (q : Chart D T)
include q

/-- Order the previous columns by comparing the available heights
at a row with room to spare. -/
theorem columns (wd : (w,d) ∈ T) (xd : (x,d) ∈ T) (ub : (u,b) ∈ T)
    (xz : (x,z) ∈ T) (vz : (v,z) ∈ T)
    (vu : Below D v u) (ux : Below D u x) (xw : Smaller D x w)
    (db : D.p d < D.p b) (dz : D.p d < D.p z) :
    q.o b < q.o d := by
  have ud := (q.order vz ub vu).trans_lt ((q.orient vz).trans (q.reverse xz xd dz))
  have ne : b ≠ d := by rintro rfl; exact lt_irrefl _ db
  rcases (q.cols ub xd ne).lt_or_gt with t|t
  · exact t
  have size := db.le.trans ((q.high ub).trans (le_mul_of_one_le_left (q.pos ub) q.big))
  have r := q.middle ub wd ud t size
  have a := q.top wd xd (q.before xd wd xw) (q.orient xd) le_rfl
  have k := mul_le_mul_of_nonneg_left r (zero_le_one.trans q.big)
  exact ((q.room ub).not_ge (ux.bound.2.trans (a.trans k))).elim

/-- An alternation at comparable heights forces the second row to extend the first. -/
theorem rows_grow (yb : (y,b) ∈ T) (wd : (w,d) ∈ T) (xd : (x,d) ∈ T)
    (ub : (u,b) ∈ T) (xz : (x,z) ∈ T) (vz : (v,z) ∈ T)
    (vu : Below D v u) (ux : Below D u x) (xy : Smaller D x y) (xw : Smaller D x w)
    (db : D.p d < D.p b) (dz : D.p d < D.p z) :
    Smaller D y w := by
  have bd := q.columns wd xd ub xz vz vu ux xw db dz
  have ib := (q.inside ub).up ux
  have id' := q.inside xd
  have ne : y ≠ w := by
    rintro rfl
    have eq := q.one yb wd xd (q.before xd yb xy) ib id'
    rw [eq] at db
    exact lt_irrefl _ db
  rcases (q.rows yb wd ne).lt_or_gt with yw|wy
  · have wx := q.before xd wd xw
    have t := q.top wd xd wx (q.orient xd) le_rfl
    have wb := wx.trans_le ((q.order ub xd ux).trans (q.orient ub).le)
    exact (q.crossing yb wd yw wb bd db.le (ib.2.trans t)).elim
  exact q.nest wd yb wy (id'.up (.inr xy))

end Chart

end
end Voronoi.OffsetOrder
