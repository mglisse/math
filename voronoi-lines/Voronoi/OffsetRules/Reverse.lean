import Voronoi.OffsetRules.Offers

/-!
# Reversing the column order at a fixed row
-/

namespace Voronoi.OffsetRules

open Finset OffsetOrder RowMarks
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {W : Finset (β × β)} {D : Ranges β} {P : β → ℝ}

namespace Rules
variable (q : Rules P W)
include q

theorem bound (xb : (x,b) ∈ W) : P b ≤ q.K*q.H x b :=
  (q.high xb).trans (le_mul_of_one_le_left (q.pos xb) q.big)

theorem early (xb : (x,b) ∈ W) (xd : (x,d) ∈ W) (t : q.o b < q.o d) :
    P d < P b :=
  (q.bound xd).trans_lt (q.jump xb xd t)

theorem distinct (xb : (x,b) ∈ W) (xd : (x,d) ∈ W) (ne : b ≠ d) : P b ≠ P d :=
  (q.cols xb xd ne).lt_or_gt.elim (fun v => (q.early xb xd v).ne') (fun v => (q.early xd xb v).ne)

theorem earlier (xb : (x,b) ∈ W) (xd : (x,d) ∈ W) (p : P d < P b) :
    q.o b < q.o d := by
  have ne : b ≠ d := by rintro rfl; exact lt_irrefl _ p
  exact ((q.cols xb xd ne).lt_or_gt).resolve_right (fun k => p.not_ge (q.early xd xb k).le)

theorem crossing (xb : (x,b) ∈ W) (yd : (y,d) ∈ W)
    (xy : q.o x < q.o y) (yb : q.o y < q.o b) (bd : q.o b < q.o d)
    (p : P d ≤ P b) (t : P b ≤ q.K*q.H y d) : False :=
  q.apart xb yd xy yb bd (q.middle yd xb (.inr rfl) yb bd t)
    (q.middle xb yd (.inl rfl) xy yb ((q.base yd).trans (p.trans (q.bound xb))))

end Rules

end
end Voronoi.OffsetRules
