import Voronoi.Copies.Names

/-!
# Lifting an order on the original labels to the copies
-/

namespace Voronoi.Copies

open Finset Exponent Exponent.Count Nearest Budget Orders Timeline
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype β]
variable {F G : α → α → Prop} {M N : Finset (Finset α)} {p : β → α} {v : α → α → β}
variable {a b k n q m D L : ℕ}

variable [LinearOrder β] {f : Finset α → Finset β} {H : Finset (Finset β)} {E : Finset (β × β)}
variable [Fintype ι] [LinearOrder ι] {A : β × β → Finset ι} {P : β → Finset ι}

omit [LinearOrder α] [LinearOrder β] [Fintype ι] [LinearOrder ι] in
theorem merge_prices (p : β → α) (P : β → Finset ι) :
    ∃ Q : α → Finset ι, weight Q ≤ weight P ∧ ∀ x, P x ⊆ Q (p x) := by
  let Q := fun x => (univ.filter fun z => p z = x).biUnion P
  refine ⟨Q,?_,fun x _ m => mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩,m⟩⟩
  have b : ∑ x, ∑ z : β with p z = x, (P z).card = weight P := sum_fiberwise _ _ _
  exact (sum_le_sum fun _ _ => card_biUnion_le).trans b.le

namespace Names
variable (h : Names M p v f)
include h

theorem good (g : Good M D) : Good (M.image f) D := by
  obtain ⟨r,inj,t⟩ := g
  refine ⟨r ∘ image p,?_,?_⟩
  · intro i hi j hj d
    have e := inj (h.inv hi).1 (h.inv hj).1 d
    exact (h.inv hi).2.symm.trans ((congrArg f e).trans (h.inv hj).2)
  intro ι _ _ φ E A P U sub resp events c
  let V := U.image (image p)
  have ss : V ⊆ M := image_subset_iff.mpr fun _ m => (h.inv (sub m)).1
  have time : Respects V r (φ ∘ f) := by
    intro i hi j hj d
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    rw [Function.comp_apply,Function.comp_apply,(h.inv (sub hl)).2,(h.inv (sub hk)).2]
    exact resp l hl k hk d
  let W := E.filter fun e => (A e).Nonempty
  let z := Prod.map p p
  let w := fun e : α × α => (v e.1 e.2,v e.2 e.1)
  have step (e) (m : e ∈ E) (i) (a : i ∈ A e) :
      w (z e) = e ∧ i ∈ contract (φ ∘ f) (occurrences V) (z e) := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (events e m a)
    obtain ⟨l,b⟩ := mem_occurrences.mp hj
    obtain ⟨k,d,u⟩ := h.ends (sub l) b
    exact ⟨Prod.ext d u,mem_image.mpr ⟨_,mem_occurrences.mpr
      ⟨mem_image_of_mem (image p) l,k⟩,congrArg φ (h.inv (sub l)).2⟩⟩
  have left (e) (m : e ∈ W) : w (z e) = e := by
    obtain ⟨b,i,a⟩ := mem_filter.mp m
    exact (step e b i a).1
  have ze : Set.InjOn z (W : Set (β × β)) := fun e m d n eq =>
    (left e m).symm.trans ((congrArg w eq).trans (left d n))
  obtain ⟨Q,bound,mon⟩ := merge_prices p P
  have tested (e) (m : e ∈ W.image z) :
      (A ∘ w) e ⊆ contract (φ ∘ f) (occurrences V) e := by
    obtain ⟨d,n,rfl⟩ := mem_image.mp m
    rw [Function.comp_apply,left d n]
    exact fun _ a => (step d (mem_filter.mp n).1 _ a).2
  have lift (x : β) {T} (s : Separated T (P x)) : Separated T (Q (p x)) := by
    intro i a j b d
    obtain ⟨u,l,r⟩ := s i a j b d
    exact ⟨u,mon x l,r⟩
  have charge : Charged (W.image z) (A ∘ w) Q := by
    intro e m
    obtain ⟨d,n,rfl⟩ := mem_image.mp m
    rw [Function.comp_apply,left d n]
    obtain ⟨a,b⟩ := c d (mem_filter.mp n).1
    exact ⟨lift _ a,lift _ b⟩
  have sz : (W.image z).card ≤ E.card := card_image_le.trans (card_filter_le _ _)
  apply le_trans _ ((t _ ss time tested charge).trans
    (Nat.mul_le_mul_left D (Nat.add_le_add sz bound)))
  unfold mass
  rw [sum_image ze]
  refine le_trans (sum_subset (show W ⊆ E from filter_subset _ _) ?_).ge ?_
  · intro e m k
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp fun a => k (mem_filter.mpr ⟨m,a⟩))
  exact sum_le_sum fun e he => by rw [Function.comp_apply,left e he]

theorem divided (g : Divided M a D) : Divided (M.image f) a D := by
  obtain ⟨z,b,t⟩ := g
  let c := z ∘ image p
  refine ⟨c,fun i m => b _ (h.inv m).1,?_⟩
  intro l m
  have sub : piece M z l ⊆ M := filter_subset _ _
  obtain ⟨i,u,rfl⟩ := mem_image.mp m
  have g₁ := t _ (mem_image_of_mem z (h.inv u).1)
  apply ((h.sub sub).good g₁).sub
  intro j hj
  obtain ⟨d,k⟩ := mem_filter.mp hj
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨(h.inv d).1,k⟩,(h.inv d).2⟩

end Names

end
end Voronoi.Copies
