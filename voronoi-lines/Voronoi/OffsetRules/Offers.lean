import Voronoi.OffsetRules.Data

/-!
# Using the first and last column and their offsets
-/

namespace Voronoi.OffsetRules

open Finset OffsetOrder RowMarks
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {W : Finset (β × β)} {D : Ranges β} {P : β → ℝ}

theorem row_mem {i : β} (m : (x,b) ∈ here W Prod.fst i) : (x,b) ∈ W ∧ x = i :=
  mem_filter.mp m

theorem offer (p : Available D S (x,b) W) : Offer D S W x b := by
  obtain ⟨hit,⟨⟨a,c⟩,m,l⟩,⟨⟨y,d⟩,n,r⟩,⟨⟨u,i⟩,f,t⟩,⟨⟨v,j⟩,g,q,h,z⟩⟩ := p
  obtain ⟨ma,rfl⟩ := row_mem m
  obtain ⟨mb,eq⟩ := row_mem n
  obtain ⟨mc,ec⟩ := row_mem f
  obtain ⟨md,ed⟩ := row_mem g
  subst y u v
  exact ⟨(mem_filter.mp hit).1,⟨c,ma,l⟩,⟨d,mb,r⟩,⟨i,mc,t⟩,
    ⟨j,md,q,h,fun k mk => z (a,k) (mem_filter.mpr ⟨mk,rfl⟩)⟩⟩

namespace Offer

variable (p : Offer D S W x b)
include p

theorem above : D.l x < D.p b := by
  obtain ⟨_,_,a,t⟩ := p.left
  exact a.trans t

theorem below : D.p b < D.r x := by
  obtain ⟨_,_,a,t,_⟩ := p.right
  exact a.trans t

theorem inside : Within D x b := ⟨p.above.le,p.below.le⟩

end Offer

end
end Voronoi.OffsetRules
