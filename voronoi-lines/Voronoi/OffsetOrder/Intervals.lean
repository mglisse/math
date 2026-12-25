import Voronoi.OffsetOrder.Data

/-!
# Order forced by two named offsets
-/

namespace Voronoi.OffsetOrder

open Finset Fast
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {D : Ranges β}

theorem Below.bound (a : Below D x y) : D.l y ≤ D.l x ∧ D.r x ≤ D.r y := by
  rcases a with rfl|u
  · exact ⟨le_rfl,le_rfl⟩
  exact ⟨u.1.le,u.2.le⟩

theorem Within.up (p : Within D x b) (a : Below D x y) : Within D y b :=
  ⟨a.bound.1.trans p.1,p.2.trans a.bound.2⟩

namespace Chart

variable (q : Chart D T)
include q

theorem before (xb : (x,b) ∈ T) (yd : (y,d) ∈ T) (p : Smaller D x y) :
    q.o y < q.o x := by
  have ne : x ≠ y := by rintro rfl; exact lt_irrefl _ p.2
  rcases (q.rows xb yd ne).lt_or_gt with t|t
  · have u := q.nest xb yd t ((q.inside xb).up (.inr p))
    exact (p.2.not_ge u.2.le).elim
  exact t

theorem order (xb : (x,b) ∈ T) (yd : (y,d) ∈ T) (p : Below D x y) :
    q.o y ≤ q.o x := by
  rcases p with rfl|s
  · exact le_rfl
  exact (q.before xb yd s).le

theorem comparable (xb : (x,b) ∈ T) (yb : (y,b) ∈ T) (ne : x ≠ y) :
    Smaller D x y ∨ Smaller D y x := by
  rcases (q.rows xb yb ne).lt_or_gt with t|t
  · exact .inr (q.nest xb yb t (q.inside yb))
  exact .inl (q.nest yb xb t (q.inside xb))

theorem reverse (xb : (x,b) ∈ T) (xd : (x,d) ∈ T) (p : D.p d < D.p b) :
    q.o b < q.o d := by
  have ne : b ≠ d := by rintro rfl; exact lt_irrefl _ p
  exact ((q.cols xb xd ne).lt_or_gt).resolve_right (fun k => p.not_ge (q.early xd xb k).le)

theorem low (yb : (y,b) ∈ T) (yg : (y,g) ∈ T) (xd : (x,d) ∈ T)
    (s : Smaller D x y) (i : Within D x b) (a : D.p g < D.p b) : D.p g < D.p d := by
  by_contra! h
  have m : Within D x g := ⟨(q.inside xd).1.trans h,(a.le.trans i.2)⟩
  have eq := q.one yb yg xd (q.before xd yb s) i m
  rw [eq] at a
  exact lt_irrefl _ a

end Chart

end
end Voronoi.OffsetOrder
