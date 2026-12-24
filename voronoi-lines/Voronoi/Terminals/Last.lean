import Voronoi.Terminals.Choices

/-!
# Discarding at most one final edge per vertex
-/

namespace Voronoi.Terminals

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α} {Y : Bool → α → Finset α} {L : Bool → Finset ι}
variable {δ : Type} {Z : Bool → α → δ}

def finalAt (U : Bool → α → γ) (F : Finset α) (P : α → α → Prop) (a : Bool) :=
  F.filter fun x => ¬(next U F P a x).Nonempty

theorem final_bound (U : Bool → α → γ) (F : Finset α)
    (t : ∀ ⦃x y⦄, x ≠ y → P x y ∨ P y x) (a : Bool) :
    (finalAt U F P a).card ≤ (F.image (U a)).card := by
  refine card_le_card_of_injOn (U a)
    (fun _ m => mem_image_of_mem _ (mem_filter.mp m).1) ?_
  intro x m y n eq
  by_contra ne
  obtain ⟨v,u⟩ := mem_filter.mp m
  obtain ⟨w,l⟩ := mem_filter.mp n
  exact (t ne).elim (fun k => u ⟨y,mem_filter.mpr ⟨w,eq,k⟩⟩)
    (fun k => l ⟨x,mem_filter.mpr ⟨v,eq.symm,k⟩⟩)

theorem prune (U : Bool → α → γ) (t : ∀ ⦃x y⦄, x ≠ y → P x y ∨ P y x)
    (big : (d+1)*vertices U F < F.card) :
    ∃ G ⊆ F, d*vertices U G < G.card ∧
      ∀ e ∈ G, ∀ a, (next U F P a e).Nonempty := by
  let T := finalAt U F P false ∪ finalAt U F P true
  have t1 : T ⊆ F := union_subset (filter_subset ..) (filter_subset ..)
  have t2 : T.card ≤ vertices U F :=
    (card_union_le ..).trans (Nat.add_le_add (final_bound U F t false) (final_bound U F t true))
  refine ⟨F \ T,sdiff_subset,?_,?_⟩
  · have l := card_sdiff_add_card_eq_card t1
    have v := Nat.mul_le_mul_left d (vertices_mono U (show F \ T ⊆ F from sdiff_subset))
    rw [Nat.add_mul,one_mul] at big
    omega
  intro e m a
  obtain ⟨k,x⟩ := mem_sdiff.mp m
  by_contra ne
  apply x
  cases a
  · exact mem_union_left _ (mem_filter.mpr ⟨k,ne⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨k,ne⟩)

end
end Voronoi.Terminals
