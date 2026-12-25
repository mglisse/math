import Voronoi.OffsetRules.Ends

/-!
# Each earlier row uses at most one position in the later interval
-/

namespace Voronoi.OffsetRules

open Finset OffsetOrder RowMarks
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {W : Finset (β × β)} {D : Ranges β} {P : β → ℝ}

structure Named (D : Ranges β) (S T W : Finset (β × β)) : Prop where
  sub : T ⊆ S
  ask : ∀ ⦃x b⦄, (x,b) ∈ T → Offer D S W x b

namespace Named
variable (p : Named D S T W)
include p

theorem hit (xb : (x,b) ∈ T) : (x,b) ∈ W := (p.ask xb).hit

theorem one (q : Rules D.p W) (xb : (x,b) ∈ T) (xd : (x,d) ∈ T) (yz : (y,z) ∈ T)
    (xy : q.o x < q.o y) (m : Within D y b) (n : Within D y d) : b = d := by
  by_contra ne
  rcases (q.distinct (p.hit xb) (p.hit xd) ne).lt_or_gt with l|t
  · exact q.single (p.ask xb) (p.ask xd) (p.ask yz) xy m n (p.sub xd) l
  exact q.single (p.ask xd) (p.ask xb) (p.ask yz) xy n m (p.sub xb) t

end Named

end
end Voronoi.OffsetRules
