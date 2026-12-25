import Voronoi.SmallStars.Pieces

/-!
# A violation with three spokes needs just six edges
-/

namespace Voronoi.SmallStars

open Finset GraphCopies LocalLists Endpoint Compression
open scoped Classical
noncomputable section

variable {Z β α : Type} {E F H W U : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {a o : Bool} {e x y z u v : Z} {L J n m : ℕ} {P R : Z → Z → Prop}

theorem few (test : ∀ F ⊆ E, Small V F → Few V F a R P) :
    Few V E a R P := by
  intro U sub m r p
  by_contra! h
  obtain ⟨W,t,sz⟩ := le_card_iff_exists_subset_card.mp (show 3 ≤ U.card from h)
  have ne : W.Nonempty := card_pos.mp (by omega)
  letI : Nonempty Z := ⟨ne.choose⟩
  unfold More at p
  choose! f g w q using p
  let B := W ∪ W.image f
  have b : B ⊆ E := by
    refine union_subset (t.trans sub) ?_
    intro z hz
    obtain ⟨e,i,rfl⟩ := mem_image.mp hz
    exact g _ (t i)
  have c := test B b (star (m.sub t) ne sz.le f (fun _ i => w _ (t i)))
    W subset_union_left (m.sub t) (fun _ i _ j => r _ (t i) _ (t j))
    (fun e i => ⟨f e,mem_union_right _ (mem_image_of_mem f i),w e (t i),q e (t i)⟩)
  omega

theorem Few.sub (p : Few V E a R P) (s : H ⊆ E) : Few V H a R P :=
  fun _ t m r g => p _ (t.trans s) m r fun _ i => (g _ i).mono s

end
end Voronoi.SmallStars
