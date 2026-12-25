import Voronoi.OffsetRules.Nested

/-!
# The five rules imply all comparisons for an arm transition
-/

namespace Voronoi.OffsetRules

open Finset OffsetOrder RowMarks
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {W : Finset (β × β)} {D : Ranges β} {P : β → ℝ}

def chart (p : Named D S T W) (q : Rules D.p W) : Chart D T where
  o := q.o
  H := q.H
  K := q.K
  big := q.big
  pos _ _ m := q.pos (p.hit m)
  rows _ _ _ _ m n := q.rows (p.hit m) (p.hit n)
  cols _ _ _ _ m n := q.cols (p.hit m) (p.hit n)
  orient _ _ m := q.orient (p.hit m)
  early _ _ _ m n := q.early (p.hit m) (p.hit n)
  inside _ _ m := (p.ask m).inside
  high _ _ m := q.high (p.hit m)
  room _ _ m := q.room (p.ask m)
  top _ _ _ _ m n := q.top (p.hit m) (p.ask n)
  middle _ _ _ _ m n := q.middle (p.hit m) (p.hit n) (.inr rfl)
  crossing _ _ _ _ m n := q.crossing (p.hit m) (p.hit n)
  nest _ _ _ _ m n := q.nest (p.ask m) (p.ask n)
  one := fun _ _ _ _ _ => p.one q

theorem enough (p : Named D S T W) (q : Nonempty (Rules D.p W)) :
    Nonempty (Chart D T) := q.map (chart p)

end
end Voronoi.OffsetRules
