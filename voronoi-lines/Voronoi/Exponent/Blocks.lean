import Voronoi.Exponent.Division

/-!
# Consecutive blocks in a finite ordered set

Use chunks of successive ranks of length floor(M/B)+1, or singletons
when M ≤ B. The last chunk can be shorter than the others.
-/

namespace Voronoi.Exponent.Ordered

open Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {S T U V : Finset α} {F : Finset (Finset α)}
variable {i j k B L : ℕ} {x y : α}

/-- Every point of U is strictly before every point of V. -/
def Before (U V : Finset α) := ∀ x ∈ U, ∀ y ∈ V, x < y

def Sorted (F : Finset (Finset α)) :=
  ∀ U ∈ F, ∀ V ∈ F, U ≠ V → Before U V ∨ Before V U

theorem Sorted.disjoint (s : Sorted F) : (F : Set (Finset α)).PairwiseDisjoint id := by
  intro U hu V hv ne
  exact disjoint_left.mpr fun x hx hy => (s _ hu _ hv ne).elim
    (fun p => (lt_irrefl x) (p x hx x hy)) (fun p => (lt_irrefl x) (p x hy x hx))

theorem singles_sorted (S : Finset α) : Sorted (singles S) := by
  intro U hu V hv ne
  obtain ⟨x,_,rfl⟩ := mem_singles.mp hu
  obtain ⟨y,_,rfl⟩ := mem_singles.mp hv
  have n : x ≠ y := by rintro rfl; exact ne rfl
  simpa [Before] using n.lt_or_gt

noncomputable def rank (S : Finset α) (x : α) : ℕ :=
  if h : x ∈ S then ((S.orderIsoOfFin rfl).symm ⟨x,h⟩).val else 0

theorem rank_lt (hx : x ∈ S) : rank S x < S.card := by
  rw [rank,dif_pos hx]
  exact Fin.isLt _

theorem rank_order (hx : x ∈ S) (hy : y ∈ S) : rank S x < rank S y ↔ x < y := by
  rw [rank,rank,dif_pos hx,dif_pos hy]
  exact (S.orderIsoOfFin rfl).symm.lt_iff_lt

theorem rank_inj : Set.InjOn (rank S) (S : Set α) := by
  intro x hx y hy eq
  apply le_antisymm <;> apply le_of_not_gt
  · intro h
    exact (rank_order hy hx |>.mpr h).ne eq.symm
  · intro h
    exact (rank_order hx hy |>.mpr h).ne eq

noncomputable def chunk (S : Finset α) (k i : ℕ) :=
  S.filter fun x => i*k ≤ rank S x ∧ rank S x < (i+1)*k

theorem chunk_before (S : Finset α) (k : ℕ) (lt : i < j) : Before (chunk S k i) (chunk S k j) := by
  intro x hx y hy
  obtain ⟨sx,_,u⟩ := mem_filter.mp hx
  obtain ⟨sy,v,_⟩ := mem_filter.mp hy
  exact (rank_order sx sy).mp (u.trans_le ((Nat.mul_le_mul_right k lt).trans v))

theorem chunk_card (S : Finset α) (k i : ℕ) : (chunk S k i).card ≤ k := by
  have a : Set.MapsTo (rank S) (chunk S k i) (Ico (i*k) ((i+1)*k) : Finset ℕ) :=
    fun _ h => mem_Ico.mpr (mem_filter.mp h).2
  have c := card_le_card_of_injOn _ a
    (rank_inj.mono (coe_subset.mpr (filter_subset _ _)))
  rw [Nat.card_Ico,Nat.succ_mul,Nat.add_sub_cancel_left] at c
  exact c

noncomputable def chunks (S : Finset α) (k B : ℕ) :=
  ((range B).image (chunk S k)).filter Finset.Nonempty

theorem chunks_sorted (S : Finset α) (k B : ℕ) : Sorted (chunks S k B) := by
  intro U hu V hv ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
  obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
  have n : i ≠ j := by rintro rfl; exact ne rfl
  exact n.lt_or_gt.imp (chunk_before S k) (chunk_before S k)

theorem chunks_division (pk : 0 < k) (range : S.card ≤ B*k) (small : k*L ≤ S.card) :
    Division S (chunks S k B) B L := by
  refine ⟨?_,fun _ h => (mem_filter.mp h).2,?_,(chunks_sorted S k B).disjoint,?_,?_⟩
  · intro U hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    exact filter_subset _ _
  · intro x hx
    let i := rank S x / k
    have low : i*k ≤ rank S x := Nat.div_mul_le_self _ _
    have hi : rank S x < (i+1)*k := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ _ pk
    have inside : x ∈ chunk S k i := mem_filter.mpr ⟨hx,low,hi⟩
    have index : i < B := (Nat.div_lt_iff_lt_mul pk).mpr ((rank_lt hx).trans_le range)
    exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr index),x,inside⟩,inside⟩
  · exact (card_filter_le _ _).trans (card_image_le.trans (card_range _).le)
  · intro U hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    exact .inr ((Nat.mul_le_mul_right _ (chunk_card _ _ _)).trans small)

theorem division (S : Finset α) (pb : 0 < B) (large : 2*L ≤ B) :
    ∃ F, Division S F B L ∧ Sorted F := by
  rcases le_or_gt S.card B with small|big
  · exact ⟨_,single_division small L,singles_sorted S⟩
  let k := S.card/B+1
  have enough : k*L ≤ S.card := by
    have c : k*B ≤ 2*S.card := by
      unfold k
      rw [Nat.add_mul,one_mul]
      have := Nat.div_mul_le_self S.card B
      omega
    exact Nat.le_of_mul_le_mul_right (calc
      k*L*B = k*B*L := by ring
      _ ≤ 2*S.card*L := Nat.mul_le_mul_right _ c
      _ = S.card*(2*L) := by ring
      _ ≤ S.card*B := Nat.mul_le_mul_left _ large) pb
  exact ⟨_,chunks_division (show 0 < k from Nat.succ_pos _)
    (Nat.lt_mul_div_succ S.card pb).le enough,chunks_sorted _ _ _⟩

end Voronoi.Exponent.Ordered
