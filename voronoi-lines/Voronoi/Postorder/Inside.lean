import Voronoi.Postorder.Five

/-!
# Only the last block of a label needs recursion
-/

namespace Voronoi.Postorder

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {V : Finset α} {T : Finset ι} {U : Finset ℕ}
variable {r : α → ℕ} {S : α → Finset ι} {z : ι → ℕ}
variable {x y : α} {i j k l t : ι} {a b d m n h u v : ℕ}

def lastBlock (z : ι → ℕ) (S : α → Finset ι) (x : α) : ℕ :=
  (S x).sup z

omit [LinearOrder ι] in
theorem le_last (m : i ∈ S x) : z i ≤ lastBlock z S x :=
  Finset.le_sup m

theorem last_lt (p : Blocks T (range n) z) (pos : 0 < n) (s : S x ⊆ T) :
    lastBlock z S x < n :=
  lt_of_not_ge fun h => by
    have le : lastBlock z S x ≤ n - 1 :=
      Finset.sup_le fun i m => Nat.le_sub_one_of_lt (mem_range.mp (p.cover i (s m)))
    omega

/-- A token which can be charged directly to its time. -/
def early (z : ι → ℕ) (S : α → Finset ι) (x : α) :=
  (S x).filter fun i => z i < lastBlock z S x ∧ ∃ j ∈ S x, i < j ∧ z j = z i

theorem Avoid.alone (av : Avoid V r S) (sub : OnTimes V S T)
    (p : Blocks T U z) (m : x ∈ V) (n : y ∈ V) (ne : x ≠ y) (lt : r x ≤ r y)
    (a : i ∈ early z S x) (b : i ∈ early z S y) : False := by
  obtain ⟨mi,_,j,mj,l,e⟩ := mem_filter.mp a
  obtain ⟨ti,h,_⟩ := mem_filter.mp b
  obtain ⟨t,mt,gt⟩ : ∃ t ∈ S y, z i < z t := by
    by_contra! h'
    exact h.not_ge (Finset.sup_le h')
  have g : z j < z t := e.trans_lt gt
  exact av m n ne lt mi ti mi mj mt le_rfl le_rfl l (p.less (sub m mj) (sub n mt) g).le

theorem Avoid.early_count (av : Avoid V r S) (sub : OnTimes V S T)
    (p : Blocks T U z) : ∑ x ∈ V, (early z S x).card ≤ T.card := by
  have dis : (↑V : Set α).PairwiseDisjoint (early z S) := by
    intro x m y n ne
    refine disjoint_left.mpr fun i a b => ?_
    rcases le_total (r x) (r y) with l | l
    · exact av.alone sub p m n ne l a b
    · exact av.alone sub p n m ne.symm l b a
  rw [← card_biUnion dis]
  exact card_le_card (biUnion_subset.mpr fun _ m => (filter_subset _ _).trans (sub m))

theorem token_cost (z : ι → ℕ) (S : α → Finset ι) (x : α) :
    (S x).card ≤ (part z (lastBlock z S x) (S x)).card +
      (early z S x).card + (contract z S x).card := by
  let A := part z (lastBlock z S x) (S x)
  let B := early z S x
  let C := S x \ (A ∪ B)
  have tail : ∀ i ∈ C, ∀ j ∈ S x, i < j → z j = z i → False := by
    intro i mi j mj l e
    obtain ⟨h,n⟩ := mem_sdiff.mp mi
    rcases (le_last (z:=z) h).eq_or_lt with q | q
    · exact n (mem_union_left _ (mem_part.mpr ⟨h,q⟩))
    · exact n (mem_union_right _ (mem_filter.mpr ⟨h,q,j,mj,l,e⟩))
  have small : C.card ≤ (contract z S x).card := by
    refine card_le_card_of_injOn z (fun _ m => mem_image_of_mem z (mem_sdiff.mp m).1) ?_
    intro i a j b e
    rcases lt_trichotomy i j with l | l | l
    · exact (tail i a j (mem_sdiff.mp b).1 l e.symm).elim
    · exact l
    · exact (tail j b i (mem_sdiff.mp a).1 l e).elim
  have cover : S x ⊆ (A ∪ B) ∪ C := by
    intro i h
    by_cases g : i ∈ A ∪ B
    · exact mem_union_left _ g
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,g⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) small))

end
end Voronoi.Postorder
