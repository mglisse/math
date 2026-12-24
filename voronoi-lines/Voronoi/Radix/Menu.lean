import Voronoi.Radix.Block

/-!
# Only two possible boundaries at each level
-/

namespace Voronoi.Radix

open Finset Repetition
open scoped Classical
noncomputable section

variable {h j i a b x y k m n u v : ℕ}

def cuts (h x : ℕ) :=
  (range (levels h)).biUnion fun j =>
    ({piece h j x * base h ^ j - 1, (piece h j x + 1) * base h ^ j - 1} : Finset ℕ)

theorem cuts_card (h x : ℕ) : (cuts h x).card ≤ 2 * levels h := by
  refine card_biUnion_le.trans ?_
  have t (j) (_ : j ∈ range (levels h)) :
      ({piece h j x * base h ^ j - 1, (piece h j x + 1) * base h ^ j - 1} :
      Finset ℕ).card ≤ 2 := by
    exact (card_insert_le ..).trans (by simp)
  exact (sum_le_sum t).trans_eq (by simp [mul_comm])

/-- The two lists have a common boundary strictly between
the extreme occupied pieces. -/
theorem shared (small : j < levels h) (e : piece h j a < piece h j b)
    (l : a ≤ x) (r : x ≤ b) :
    ∃ k ∈ boundaries h j a b, k ∈ cuts h x := by
  have y : piece h j a ≤ piece h j x := Nat.div_le_div_right l
  have z : piece h j x ≤ piece h j b := Nat.div_le_div_right r
  rcases y.eq_or_lt with q|q
  · have t : piece h j x + 1 ∈ Ioc (piece h j a) (piece h j b) :=
      mem_Ioc.mpr ⟨by omega,by omega⟩
    exact ⟨_,mem_image_of_mem _ t,mem_biUnion.mpr ⟨j,mem_range.mpr small,by simp⟩⟩
  have t : piece h j x ∈ Ioc (piece h j a) (piece h j b) := mem_Ioc.mpr ⟨q,z⟩
  exact ⟨_,mem_image_of_mem _ t,mem_biUnion.mpr ⟨j,mem_range.mpr small,by simp⟩⟩

end
end Voronoi.Radix
