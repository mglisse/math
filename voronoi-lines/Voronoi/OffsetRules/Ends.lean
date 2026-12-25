import Voronoi.OffsetRules.Distances

/-!
# An earlier row meeting a later interval extends past both ends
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

theorem nest (p : Offer D S W x b) (t : Offer D S W y d)
    (xy : q.o x < q.o y) (m : Within D y b) : Smaller D y x := by
  constructor
  · by_contra! h
    obtain ⟨j,u,a,c⟩ := p.left
    obtain ⟨i,v,w⟩ := p.low
    exact q.no_three t v u p.hit (w.trans_lt a) c (h.trans w.ge) m.2 xy
  by_contra! h
  obtain ⟨j,u,a,c,_⟩ := p.right
  obtain ⟨i,v,w⟩ := p.high
  exact q.no_three t p.hit u v a (c.trans_eq w.symm) m.1 (w.le.trans h) xy

theorem single (p : Offer D S W x b) (t : Offer D S W x d) (k : Offer D S W y z)
    (xy : q.o x < q.o y) (m : Within D y b) (n : Within D y d)
    (hit : (x,d) ∈ S) (l : D.p b < D.p d) : False := by
  obtain ⟨i,t₀,g,_,f⟩ := p.right
  exact q.no_three k p.hit t₀ t.hit g (f _ hit l) m.1 n.2 xy

end Rules

end
end Voronoi.OffsetRules
