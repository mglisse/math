import Voronoi.Endpoint.Samples

/-!
# Counting cliques with local orders
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {k n C D K t : ℕ}

open Exponent

variable {L : ℕ}

namespace Decode

variable (f : Flow B C D φ) (G : Board φ B L)
variable {S : Finset α} {i : ι} {x y : α}

def used (S : Finset α) (i : ι) :=
  f.copies.filter fun e => e.2.1 ∈ S ∧ e.2.2 ∈ S ∧ e.2.1 ≠ e.2.2 ∧ i ∈ serves f e

theorem member (a : x ∈ S) (b : y ∈ S) (ne : x ≠ y)
    (w : Flow.Complete B S i) (g : 1 ≤ 2 * f.live x y (φ x i)) :
    (f.first x y (φ x i),x,y) ∈ used f S i := by
  refine mem_filter.mpr ⟨?_,a,b,ne,mem_filter.mpr ⟨mem_univ _,w _ a _ b ne,g,rfl⟩⟩
  have slot : f.first x y (φ x i) ∈ f.slots x y :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,g⟩)
  exact mem_biUnion.mpr ⟨(x,y),mem_univ _,mem_image_of_mem (fun j => (j,(x,y))) slot⟩

theorem covered (m : Flow.Complete B S i) : Storage.Covers (used f S i) S := by
  intro x hx y hy ne
  have g : 1 ≤ f.live x y (φ x i) + f.live y x (φ y i) := by
    rcases m x hx y hy ne with a|a
    · exact f.enough _ _ _ a
    · rw [add_comm]; exact f.enough _ _ _ a
  by_cases a : 1 ≤ 2 * f.live x y (φ x i)
  · exact ⟨_,member f hx hy ne m a,.inl ⟨rfl,rfl⟩⟩
  · have b : 1 ≤ 2 * f.live y x (φ y i) := by linarith
    exact ⟨_,member f hy hx ne.symm m b,.inr ⟨rfl,rfl⟩⟩

theorem available (S : Finset α) (i : ι) : Reads (used f S i) S (size f G) (explore f G) := by
  constructor
  · intro e he
    obtain ⟨x,y,n,_⟩ := (mem_filter.mp he).2
    exact ⟨x,y,n⟩
  · intro e a g b
    exact read f G (mem_filter.mp a).2.2.2.2 (mem_filter.mp b).2.2.2.2

include f G in
theorem count (M : Finset (Finset α))
    (h : ∀ S ∈ M, S.card = k+2 ∧ ∃ t, Flow.Complete B S t) :
    M.card ≤ 4*C*((k+1)*(2*(L*(4*D))))^k := by
  let sets (e : Record ι α) :=
    (Storage.generate (explore f G) {e} k).image fun F => F.biUnion ends
  have sub : M ⊆ f.copies.biUnion sets := by
    intro S hs
    obtain ⟨s,t,q⟩ := h S hs
    obtain ⟨e,he,F,mF,_,g⟩ := reconstruct s (available f G S t) (covered f q)
    exact mem_biUnion.mpr ⟨e,(mem_filter.mp he).1,mem_image.mpr ⟨F,mF,g⟩⟩
  refine (card_le_card sub).trans ((Storage.union_card_le _ _ ?_).trans
    (Nat.mul_le_mul_right _ f.copies_size))
  intro e _
  exact card_image_le.trans (Storage.generate_card _ _ (choices f G) k
    (by rw [card_singleton]; omega))

end Decode

theorem cliques (M : Finset (Finset α)) (h : LocalBudget φ B n K) (l : SmallAt φ B)
    (pn : 0 < n) (G : Board φ B L)
    (m : ∀ S ∈ M, S.card = k+2 ∧ ∃ t, Flow.Complete B S t) :
    M.card ≤ 16*n*((k+1)*(2*(L*(4*scale K))))^k := by
  obtain ⟨f⟩ := flow_at h l pn
  exact (Decode.count f G M m).trans_eq (by ring)

end
end Voronoi.Endpoint
