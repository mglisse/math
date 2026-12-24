import Voronoi.Spots.Obtain

/-!
# Choosing disjoint requests before assigning colors
-/

namespace Voronoi.Spots

open Finset
open scoped Classical
noncomputable section


/-- Inspect rows in increasing size. Keep a row if one of its keys
has a region disjoint from all earlier retained regions for that
key. Every retained row publishes all its keys. -/
theorem greedy {ι κ β : Type} [Nonempty κ] (M : Finset ι) (d : ι → ℝ)
    (A : ι → Finset κ) (R : ι → Set β) (p : ∀ i ∈ M, (R i).Nonempty) :
    ∃ B ⊆ M,
      (∀ i ∈ M, ∀ e ∈ A i, ∃ j ∈ B, e ∈ A j ∧ d j ≤ d i ∧ ∃ z ∈ R j, z ∈ R i) ∧
        ∃ f : ι → κ, (∀ i ∈ B, f i ∈ A i) ∧
          ∀ i ∈ B, ∀ j ∈ B, f i = f j → ∀ z ∈ R i, z ∈ R j → i = j := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    rcases M.eq_empty_or_nonempty with rfl|u
    · exact ⟨∅,by simp,by simp,fun _ => Classical.arbitrary κ,by simp⟩
    obtain ⟨i,m,w⟩ := M.exists_max_image d u
    obtain ⟨B,h,c,f,g,l⟩ := ih _ (erase_ssubset m) (fun _ x => p _ (mem_of_mem_erase x))
    have s := h.trans (erase_subset i M)
    by_cases q : ∀ e ∈ A i, ∃ j ∈ B, e ∈ A j ∧ ∃ z ∈ R j, z ∈ R i
    · refine ⟨B,s,?_,f,g,l⟩
      intro j mj e me
      rcases eq_or_ne j i with rfl|v
      · obtain ⟨k,t,r,z⟩ := q e me
        exact ⟨k,t,r,w k (s t),z⟩
      exact c _ (mem_erase.mpr ⟨v,mj⟩) _ me
    push Not at q
    obtain ⟨e,he,bad⟩ := q
    let F := Function.update f i e
    have old {j} (t : j ∈ B) : F j = f j :=
      Function.update_of_ne (mem_erase.mp (h t)).1 _ _
    have new : F i = e := Function.update_self ..
    refine ⟨insert i B,insert_subset m s,?_,F,?_,?_⟩
    · intro j mj a ma
      rcases eq_or_ne j i with rfl|v
      · obtain ⟨z,t⟩ := p j mj
        exact ⟨j,mem_insert_self ..,ma,le_rfl,z,t,t⟩
      obtain ⟨k,t,r,z⟩ := c _ (mem_erase.mpr ⟨v,mj⟩) _ ma
      exact ⟨k,mem_insert_of_mem t,r,z⟩
    · intro j mj
      rcases mem_insert.mp mj with rfl|t
      · rwa [new]
      rw [old t]; exact g _ t
    intro j mj k mk eq z a b
    change F j = F k at eq
    rcases mem_insert.mp mj with rfl|t <;> rcases mem_insert.mp mk with rfl|u
    · rfl
    · rw [new,old u] at eq
      exact (bad k u (eq.symm ▸ g _ u) z b a).elim
    · rw [old t,new] at eq
      exact (bad j t (eq ▸ g _ t) z a b).elim
    rw [old t,old u] at eq
    exact l _ t _ u eq z a b

end
end Voronoi.Spots
