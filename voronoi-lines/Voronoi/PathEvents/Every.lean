import Voronoi.Branches.Count

/-!
# Leaving a spare event between the chosen occurrences
-/

namespace Voronoi.PathEvents

open Finset Timeline Rounding
open scoped Classical
noncomputable section

variable {ι κ α : Type} [LinearOrder ι] [LinearOrder κ]
variable {T U : Finset ι} {B : α × α → Finset ι} {D : α × α → Finset κ}
variable {v : ι → κ} {m n h : ℕ}

def Gaps (T U : Finset ι) :=
  ∀ i ∈ U, ∀ j ∈ U, i < j → ∃ k ∈ T, i < k ∧ k < j

theorem every (T : Finset ι) : ∃ U ⊆ T, T.card ≤ 2*U.card ∧ Gaps T U := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|a
    · exact ⟨∅,Subset.rfl,by simp,by simp [Gaps]⟩
    let i := T.min' a
    have m : i ∈ T := min'_mem _ _
    have c := card_erase_add_one m
    rcases (T.erase i).eq_empty_or_nonempty with t|b
    · rw [t,card_empty] at c
      exact ⟨{i},singleton_subset_iff.mpr m,by rw [card_singleton]; omega,by simp [Gaps]⟩
    let k := (T.erase i).min' b
    have z : k ∈ T.erase i := min'_mem _ _
    have ct := card_erase_add_one z
    have sub : (T.erase i).erase k ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
    obtain ⟨U,u,p,g⟩ := ih _ (ssubset_iff_of_subset sub |>.mpr
      ⟨i,m,fun l => (mem_erase.mp (mem_erase.mp l).2).1 rfl⟩)
    have earlier : i < k := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp z).2) (mem_erase.mp z).1.symm
    have later (x) (y : x ∈ U) : k < x :=
      lt_of_le_of_ne (min'_le _ _ (mem_erase.mp (u y)).2) (mem_erase.mp (u y)).1.symm
    refine ⟨insert i U,insert_subset m (u.trans sub),?_,?_⟩
    · rw [card_insert_of_notMem (fun y => (earlier.trans (later i y)).false)]
      omega
    intro x h y l e
    rcases mem_insert.mp l with rfl|a
    · exact (e.not_ge (min'_le _ _ (insert_subset m (u.trans sub) h))).elim
    rcases mem_insert.mp h with rfl|b
    · exact ⟨k,(mem_erase.mp z).2,earlier,later _ a⟩
    obtain ⟨v,j,w⟩ := g x b y a e
    exact ⟨v,sub j,w⟩

end
end Voronoi.PathEvents
