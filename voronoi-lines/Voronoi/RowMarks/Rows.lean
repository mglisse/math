import Voronoi.RowMarks.Choose
import Voronoi.OffsetOrder.Data

/-!
# Marking columns by their permanent offsets
-/

namespace Voronoi.RowMarks

open Finset
open scoped Classical
noncomputable section


open OffsetOrder

variable {β : Type} {S T E : Finset (β × β)} {D : Ranges β} {P : β → ℝ}

def Available (D : Ranges β) (S : Finset (β × β)) (e : β × β) (W : Finset (β × β)) :=
  Gap (fun f => D.p f.2) (D.l e.1) (D.r e.1) (here S Prod.fst e.1) e
    (here W Prod.fst e.1)

def Prepared (D : Ranges β) (S E : Finset (β × β)) :=
  ∀ e ∈ S, ∃ W ⊆ here E Prod.fst e.1, W.card ≤ 5 ∧ Available D S e W

theorem Available.mono {e : β × β} (p : Available D S e T) (sub : T ⊆ E) :
    Available D S e E :=
  Gap.mono p (filter_subset_filter _ sub) Subset.rfl

theorem select (g : Independent E Prod.fst (fun e => P e.2)) :
    ∃ (l r : β → ℝ) (S : Finset (β × β)), S ⊆ E ∧
      E.card ≤ 4*(E.image Prod.fst).card + 2*S.card ∧
      Prepared ⟨P,l,r⟩ S E := by
  obtain ⟨l,r,F,q⟩ := marks g
  refine ⟨l,r,_,kept_sub,q.total,?_⟩
  intro e m
  obtain ⟨W,w,sm,p⟩ := q.offer m
  refine ⟨W,w,sm,?_⟩
  apply Gap.mono p _ Subset.rfl
  exact fun _ t => mem_filter.mpr ⟨t,(mem_filter.mp (w t)).2⟩

end
end Voronoi.RowMarks
