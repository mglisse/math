import Voronoi.OffsetRules.Reverse

/-!
# Two jumps in the offset beyond a kept edge
-/

namespace Voronoi.OffsetRules

open Finset OffsetOrder RowMarks
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {W : Finset (β × β)} {D : Ranges β} {P : β → ℝ}

namespace Rules
variable (q : Rules D.p W)
include q

theorem room (p : Offer D S W x b) : q.K*(q.K*q.H x b) < D.r x := by
  obtain ⟨i,m,a,c,_⟩ := p.right
  obtain ⟨j,n,t⟩ := p.high
  have g := q.jump m p.hit (q.earlier m p.hit a)
  have f := q.jump n m (q.earlier n m (c.trans_eq t.symm))
  exact (mul_le_mul_of_nonneg_left (g.le.trans (q.high m)) (zero_le_one.trans q.big)).trans_lt
    (f.trans_eq t)

theorem top (xb : (x,b) ∈ W) (p : Offer D S W y d)
    (xy : q.o x < q.o y) (yb : q.o y < q.o b) (t : D.p d ≤ D.p b) : D.r y ≤ q.K*q.H x b := by
  obtain ⟨z,m,e⟩ := p.high
  rw [← e]
  exact (q.high m).trans (q.middle xb m (.inl rfl) xy yb ((q.base p.hit).trans (t.trans (q.bound xb))))

theorem no_three (p : Offer D S W y g) (m : (x,b) ∈ W) (n : (x,d) ∈ W) (o : (x,z) ∈ W)
    (bd : D.p b < D.p d) (dz : D.p d < D.p z) (l : D.l y ≤ D.p b) (r : D.p z ≤ D.r y)
    (xy : q.o x < q.o y) : False := by
  obtain ⟨c,u,v⟩ := p.low
  obtain ⟨j,w,t⟩ := p.high
  exact q.exclude m n o w bd dz ((q.base u).trans (v.le.trans l)) (r.trans t.ge) xy

end Rules

end
end Voronoi.OffsetRules
