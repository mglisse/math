import Voronoi.ColumnChoices.Count

/-!
# Adding a reference to every tested edge
-/

namespace Voronoi.ColumnChoices

open Finset Log.Cut.Overlap OffsetWalks
open scoped Classical
noncomputable section

variable {β : Type} {E F W : Finset (β × β)} {e f k : β × β}
variable {n m h r : ℕ} {P : Fin n → (β × β) → (β × β) → Prop}
variable {T U : Finset (Fin n)}

theorem expand (sub : F ⊆ E) (root : e ∈ F) (w : W ⊆ near F e (h+2)) (size : W.card ≤ 30)
    (Q : (β × β) → (β × β) → Prop)
    (earlier : ∀ x ∈ F, ∃ y ∈ E, y.2 = x.2 ∧ y.1 ≠ x.1 ∧ Q y x) :
    ∃ B ⊆ near E e (h+3), B.card ≤ 61 ∧ e ∈ B ∧ W ⊆ B ∧
      ∀ x ∈ W, ∃ y ∈ B, y.2 = x.2 ∧ y.1 ≠ x.1 ∧ Q y x := by
  haveI : Nonempty (β × β) := ⟨e⟩
  choose! f a b c d using earlier
  let B := insert e (W ∪ W.image f)
  have ss : W ⊆ F := w.trans (filter_subset _ _)
  have inc : W ⊆ B := Subset.trans subset_union_left (subset_insert _ _)
  have extra (x) (m : x ∈ W) : f x ∈ B := mem_insert_of_mem
    (mem_union_right _ (mem_image_of_mem _ m))
  refine ⟨B,?_,?_,mem_insert_self ..,inc,fun x m =>
    ⟨_,extra x m,b x (ss m),c x (ss m),d x (ss m)⟩⟩
  · apply insert_subset (same (sub root))
    apply union_subset
    · exact fun _ m => mem_near.mpr (((mem_near.mp (w m)).sub sub).long (by omega))
    intro y m
    obtain ⟨x,g,rfl⟩ := mem_image.mp m
    exact mem_near.mpr (((mem_near.mp (w g)).sub sub).next (.inr (b _ (ss g)).symm) (a _ (ss g)))
  refine (card_insert_le ..).trans ?_
  have t := (card_union_le W (W.image f)).trans (Nat.add_le_add_left card_image_le _)
  omega

end
end Voronoi.ColumnChoices
