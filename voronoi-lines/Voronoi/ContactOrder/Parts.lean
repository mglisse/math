import Voronoi.ContactOrder.Weights

/-!
# Paying once for each incident class
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

open Timeline Endpoint

variable {α β ι : Type} [Fintype α] {L C D n m : ℕ}
variable {E F : Finset (α × α)} {p : α → ℕ}

def values (E : Finset (α × α)) (f : α × α → β) (a : Bool) (x : α) : Finset β :=
  (E.filter fun e => side a e = x).image f

omit [Fintype α] in
theorem value {e : α × α} (z : e ∈ E) (f : α × α → β) (a : Bool) :
    f e ∈ values E f a (side a e) :=
  mem_image_of_mem _ (mem_filter.mpr ⟨z,rfl⟩)

theorem by_code (f : α × α → β)
    (bound : ∀ a x, (values E f a x).card ≤ n)
    (pay : ∀ F ⊆ E, F.Nonempty → (∀ e ∈ F, ∀ w ∈ F, f e = f w) → Cheap F C) :
    Cheap E (C*(2*n)) := by
  intro p
  let B x := values E f false x ∪ values E f true x
  let w (y : β) x := if y ∈ B x then p x else 0
  have t (x : α) : ∑ y ∈ E.image f, w y x ≤ 2*n*p x := by
    have size : (B x).card ≤ 2*n :=
      (card_union_le _ _).trans ((Nat.add_le_add (bound false x) (bound true x)).trans_eq
        (two_mul _).symm)
    unfold w
    rw [← sum_filter]
    refine le_trans (sum_const_nat (fun _ _ => rfl)).le (Nat.mul_le_mul_right _ ?_)
    exact (card_le_card (fun _ h => (mem_filter.mp h).2)).trans size
  have total : ∑ y ∈ E.image f, ∑ x, w y x ≤ 2*n*∑ x, p x := by
    rw [sum_comm,mul_sum]
    exact sum_le_sum (fun x _ => t x)
  rw [← sum_fiberwise_of_maps_to (s:=E) (t:=E.image f) (g:=f)
    (fun z h => mem_image_of_mem _ h), mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left C total)
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨e,z,rfl⟩ := mem_image.mp hy
  let F := E.filter fun u => f u = f e
  have h := pay F (filter_subset _ _) ⟨e,mem_filter.mpr ⟨z,rfl⟩⟩
    (fun _ a _ b => (mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)
  apply le_trans _ (h (w (f e)))
  apply sum_le_sum
  intro z hz
  obtain ⟨m,r⟩ := mem_filter.mp hz
  have l : f e ∈ B z.1 := r ▸ mem_union_left _ (value m f false)
  have k : f e ∈ B z.2 := r ▸ mem_union_right _ (value m f true)
  simp only [w,if_pos l,if_pos k,le_refl]

theorem finite_code [Fintype β] (f : α × α → β) (size : Fintype.card β ≤ n)
    (pay : ∀ F ⊆ E, F.Nonempty → (∀ e ∈ F, ∀ w ∈ F, f e = f w) → Cheap F C) :
    Cheap E (C*(2*n)) :=
  by_code f (fun _ _ => (card_le_univ _).trans size) pay

theorem two_parts (P : α × α → Prop)
    (g : ∀ F ⊆ E, (∀ e ∈ F, P e) → Cheap F C)
    (h : ∀ F ⊆ E, (∀ e ∈ F, ¬ P e) → Cheap F D) :
    Cheap E (C+D) := by
  intro p
  have l := g (E.filter P) (filter_subset _ _) (fun _ m => (mem_filter.mp m).2) p
  have r := h (E.filter fun z => ¬ P z) (filter_subset _ _) (fun _ m => (mem_filter.mp m).2) p
  rw [add_mul]
  exact (sum_filter_add_sum_filter_not E P _).symm.le.trans (Nat.add_le_add l r)

end
end Voronoi.ContactOrder
