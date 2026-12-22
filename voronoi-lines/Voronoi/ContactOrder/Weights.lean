import Voronoi.Endpoint.Abstract
import Voronoi.Orders.Density

/-!
# Weights on vertices with copies
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

open Timeline Endpoint

variable {α β ι : Type} [Fintype α] [LinearOrder ι] {L C D n m : ℕ}
variable {E F : Finset (α × α)} {p : α → ℕ}
variable {H H' : Finset (Tag α ι × Tag α ι)}

omit [Fintype α] in
theorem fibers {S : Finset β} {B : Finset α} (g : β → α) (w : β → ℕ)
    (s : ∀ z ∈ S, g z ∈ B) (size : ∀ c ∈ B, (S.filter fun z => g z = c).card ≤ L)
    (fee : ∀ z ∈ S, w z ≤ p (g z)) : ∑ z ∈ S, w z ≤ L * ∑ c ∈ B, p c := by
  rw [← sum_fiberwise_of_maps_to s w,mul_sum]
  refine sum_le_sum fun c h => ?_
  calc
    _ ≤ ∑ _ ∈ S.filter (fun z => g z = c), p c := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨k,rfl⟩ := mem_filter.mp hz
      exact fee z k
    _ = _ := sum_const_nat (fun _ _ => rfl)
    _ ≤ _ := Nat.mul_le_mul_right _ (size c h)

omit [Fintype α] in
theorem fewer (c : Copies H L) (s : H' ⊆ H) : Copies H' L :=
  fun a t e => (card_le_card (filter_subset_filter _ s)).trans (c a t e)

theorem one_end (a : Bool) (d : ∀ c, (E.filter fun z => side a z = c).card ≤ D) :
    Cheap E D := by
  intro p
  refine fibers (side a) _ (fun _ _ => mem_univ _) (fun c _ => d c) ?_
  cases a
  · exact fun _ _ => min_le_left _ _
  · exact fun _ _ => min_le_right _ _

variable [Fintype ι]

theorem per_label (c : Copies H L) (p : Tag α ι → ℕ) (e : α × α) (a : Bool) :
    ∑ z ∈ H with labels z = e, min (p z.1) (p z.2) ≤
      L * ∑ t : Tag α ι with t.1 = side a e, p t := by
  refine fibers (side a) _ ?_ ?_ ?_
  · intro z hz
    obtain ⟨_,rfl⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _,by cases a <;> rfl⟩
  · intro t _
    rw [filter_filter]
    refine le_trans (card_le_card ?_) (c a t e)
    intro z h
    simp only [mem_filter] at h ⊢
    exact ⟨h.1,h.2.2,h.2.1⟩
  · cases a
    · exact fun _ _ => min_le_left _ _
    · exact fun _ _ => min_le_right _ _

theorem projected (c : Copies H L) (d : Cheap (H.image labels) C) : Cheap H (L*C) := by
  intro p
  let m := fun x => ∑ t : Tag α ι with t.1 = x, p t
  have t : ∑ x, m x = ∑ t, p t := sum_fiberwise _ _ _
  rw [← sum_fiberwise_of_maps_to (s:=H) (t:=H.image labels) (g:=labels)
    (fun z h => mem_image_of_mem _ h), mul_assoc,← t]
  apply le_trans _ (Nat.mul_le_mul_left L (d m))
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  rcases le_total (m e.1) (m e.2) with h|h
  · rw [min_eq_left h]; exact per_label c p e false
  · rw [min_eq_right h]; exact per_label c p e true

end
end Voronoi.ContactOrder
