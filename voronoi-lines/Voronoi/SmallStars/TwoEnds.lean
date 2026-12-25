import Voronoi.SmallStars.Reach

/-!
# An edge with no continuation or one of two continuing spokes
-/

namespace Voronoi.SmallStars

open Finset GraphCopies LocalLists Endpoint Compression
open scoped Classical
noncomputable section

variable {Z β α : Type} {E F H W U : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {a o : Bool} {e x y z u v : Z} {L J n m : ℕ} {P R : Z → Z → Prop}

open Log.Cut.Overlap (Thin)

theorem one_end (a : Bool)
    (bound : ∀ F ⊆ E, Meet V F a → F.card ≤ J) : ThinAt V E J := by
  apply (thinAt_iff a).mpr
  refine Thin.of_charged ⟨fun y => E.filter (fun e => V a e = y),fun _ => ∅,?_,
    by simp,fun _ m => Or.inl (mem_filter.mpr ⟨m,rfl⟩)⟩
  intro y
  exact bound _ (filter_subset _ _) fun _ m _ h => (mem_filter.mp m).2.trans (mem_filter.mp h).2.symm

theorem continuing (p : Few V E true (fun _ _ => True) (· ≠ ·)) : ThinAt V E 2 := by
  let d := More V E false (· ≠ ·)
  let A (x) := E.filter (fun e => V false e = x ∧ ¬d e)
  let B (y) := E.filter (fun e => V true e = y ∧ d e)
  refine Thin.of_charged ⟨A,B,?_,?_,?_⟩
  · intro x
    refine le_trans (card_le_one.mpr ?_) (by decide)
    intro e h w i
    obtain ⟨_,l,c⟩ := mem_filter.mp h
    obtain ⟨k,r,_⟩ := mem_filter.mp i
    exact Classical.byContradiction fun ne => c ⟨w,k,l.trans r.symm,ne⟩
  · intro y
    refine p (B y) (filter_subset _ _) ?_ (fun _ _ _ _ => trivial)
      (fun _ h => (mem_filter.mp h).2.2)
    intro e h w i
    exact (mem_filter.mp h).2.1.trans (mem_filter.mp i).2.1.symm
  intro e h
  by_cases k : d e
  · exact .inr (mem_filter.mpr ⟨h,rfl,k⟩)
  exact .inl (mem_filter.mpr ⟨h,rfl,k⟩)

end
end Voronoi.SmallStars
