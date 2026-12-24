import Voronoi.Lookup.Draw

/-!
# Keeping the first use of a ticket
-/

namespace Voronoi.Lookup

open Finset Timeline Endpoint Joint Menu Tickets
open scoped Classical
noncomputable section

variable {ι κ τ : Type} [DecidableEq ι] [LinearOrder τ] {M : ℕ}

/-- One mark at the earliest occupied time of each used ticket. -/
theorem representatives (I : Finset ι) (stock : Finset κ)
    (key : ι → κ) (time : ι → τ) (mem : ∀ i ∈ I, key i ∈ stock) (size : stock.card ≤ M) :
    ∃ first : ι → ι, (I.image first).card ≤ M ∧
      ∀ i ∈ I, first i ∈ I ∧ key (first i) = key i ∧ time (first i) ≤ time i := by
  rcases isEmpty_or_nonempty ι with h|h
  · have eq : I = ∅ := eq_empty_iff_forall_notMem.mpr fun i => isEmptyElim i
    exact ⟨id,by simp [eq],fun i => isEmptyElim i⟩
  have g (a) (ha : a ∈ I.image key) : ∃ j ∈ cl I key a,
      ∀ i ∈ cl I key a, time j ≤ time i :=
    exists_min_image _ _ (cl_image ha)
  choose! pick hit low using g
  refine ⟨pick ∘ key,?_,?_⟩
  · rw [← image_image]
    exact card_image_le.trans ((card_le_card (image_subset_iff.mpr mem)).trans size)
  · intro i hi
    have m := mem_image_of_mem key hi
    obtain ⟨x,y⟩ := mem_cl.mp (hit _ m)
    exact ⟨x,y,low _ m i (self _ hi)⟩

end
end Voronoi.Lookup
