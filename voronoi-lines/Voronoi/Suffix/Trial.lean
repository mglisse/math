import Voronoi.Suffix.Family

/-!
# Converting a trial to the physical graph test
-/

namespace Voronoi.Suffix

open Finset Timeline Endpoint Tickets Joint Lookup Relation
open scoped Classical
noncomputable section

variable {ι α β γ κ δ : Type} {i j k : ι} {u : ι → ℕ} {R P : ι → ι → Prop}
variable {s t L M h b C r D : ℕ} {a e : Bool} {o : Option Bool}

namespace Board
variable (f : Board ι α β γ) [Fintype ι] [Nonempty ι]

theorem check (h : f.Test u o b L C) : (f.family u o).Test b L C := by
  intro δ _ E n v q x s
  have ends (k) e (m : e ∈ E) (a) :
      v (side a e) = side a (f.ports o (x k e)) := by
    rw [s.ports _ m,← s.used k _ m]
    exact f.vert ..
  apply h E (fun e => (n e).val) (label ∘ v) q x
  refine ⟨?_,?_,fun k e m => congrArg Subtype.val (s.used k e m),s.later,?_,?_⟩
  · intro k e m a
    rw [Function.comp_apply,ends k _ m,f.label_eq]
  · intro a y r
    by_cases w : r ∈ f.tags
    · refine (card_le_card ?_).trans (s.copies a y ⟨r,w⟩)
      simp [Subtype.ext_iff]
    have z : (E.filter fun e => side a e = y ∧ (n e).val = r) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e m
      exact w ((mem_filter.mp m).2.2 ▸ (n e).property)
    rw [z,card_empty]
    exact Nat.zero_le _
  · intro k e m a
    obtain ⟨l,w⟩ := s.linked k e m a
    refine ⟨l,?_⟩
    rw [ends k _ m] at w
    change (f.rooms u _).room _ _ = (f.rooms u _).room _ _ at w
    rw [f.axis_tree] at w
    exact (room _).mp w
  intro k l e m w t ne z
  obtain _|a := o
  · exact (ne rfl).elim
  have r := ends k _ m true
  have d := ends l _ t true
  change v e.2 = _ at r
  change v w.2 = _ at d
  rw [z] at r
  exact congrArg Prod.snd (Sum.inr.inj (r.symm.trans d))

end Board

end
end Voronoi.Suffix
