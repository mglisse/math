import Voronoi.ContactOrder.Count

/-!
# Counting actual unordered pairs in either size of marked set
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest
open scoped Classical
noncomputable section

variable {α : Type} {L : Finset (AffineSubspace ℝ R3)} {A : ↥L → Site R3} {k : ℕ} {R : ℝ}

variable [LinearOrder α]

theorem supported_le (M : Finset (Finset α)) :
    (Exponent.Count.support M).card ≤ (M.biUnion fun i => i.powersetCard 2).card := by
  let f (z : α × α) : Finset α := {z.1,z.2}
  have d {e} (m : e ∈ Exponent.Count.support M) : e.1 < e.2 := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp m
    exact (mem_two.mp h).2.2
  refine card_le_card_of_injOn f ?_ ?_
  · intro e h
    obtain ⟨i,m,v⟩ := mem_biUnion.mp h
    obtain ⟨x,y,t⟩ := mem_two.mp v
    exact mem_biUnion.mpr ⟨i,m,mem_powersetCard.mpr
      ⟨insert_subset x (singleton_subset_iff.mpr y),by simp [f,t.ne]⟩⟩
  intro e m w n eq
  have a : e.1 ∈ f w := eq ▸ (by simp [f] : e.1 ∈ f e)
  have b : e.2 ∈ f w := eq ▸ (by simp [f] : e.2 ∈ f e)
  simp only [f,mem_insert,mem_singleton] at a b
  rcases a with r|r <;> rcases b with l|l
  · exact ((d m).ne (r.trans l.symm)).elim
  · exact Prod.ext r l
  · have s := d m
    rw [r,l] at s
    exact (d n).not_gt s |>.elim
  · exact ((d m).ne (r.trans l.symm)).elim

omit [LinearOrder α] in
theorem mix {M : Finset (Finset α)} {p : ℕ → Finset α → Prop} {C : ℝ}
    (size : ∀ i ∈ M, i.card = 3 ∨ i.card = 4)
    (test : ∀ i ∈ M, ∀ k, i.card = k+2 → p k i)
    (count : ∀ k, 1 ≤ k → k ≤ 2 → ∀ A ⊆ M, (∀ i ∈ A, p k i) → (A.card:ℝ) ≤ C) :
    (M.card:ℝ) ≤ 2*C := by
  let P (i : Finset α) := i.card = 3
  have l := count 1 (by decide) (by decide) (M.filter P) (filter_subset _ _)
    (fun i h => test i (mem_filter.mp h).1 _ (mem_filter.mp h).2)
  have r := count 2 (by decide) (by decide) (M.filter (fun i => ¬P i)) (filter_subset _ _)
    (fun i h => test i (mem_filter.mp h).1 _
      ((size i (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2))
  have v := Nat.cast_add (R:=ℝ) (M.filter P).card (M.filter fun i => ¬P i).card
  rw [card_filter_add_card_filter_not] at v
  linarith only [v,l,r]

end
end Voronoi.ContactOrder
