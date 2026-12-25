import Voronoi.OffsetTests.Surround

/-!
# The union of the local test sets
-/

namespace Voronoi.OffsetTests

open Finset OffsetOrder OffsetWalks OffsetRules RowMarks
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {W : Finset (β × β)} {D : Ranges β} {P : β → ℝ}

theorem expand (sub : S ⊆ E) (p : Prepared D S E)
    (u : T ⊆ near S e (h+1)) (l : T.card ≤ 6) :
    ∃ W ⊆ near E e (h+2), W.card ≤ 30 ∧ Named D S T W := by
  have t : T ⊆ S := u.trans (filter_subset ..)
  choose! A a c g using fun f (m : f ∈ T) => p f (t m)
  let W := T.biUnion A
  have few : W.card ≤ 30 := calc
    _ ≤ ∑ f ∈ T, (A f).card := card_biUnion_le
    _ ≤ ∑ _ ∈ T, 5 := sum_le_sum c
    _ ≤ 30 := by rw [sum_const,smul_eq_mul]; omega
  have within : W ⊆ near E e (h+2) := by
    intro k m
    obtain ⟨f,n,b⟩ := mem_biUnion.mp m
    obtain ⟨v,d⟩ := mem_filter.mp (a f n b)
    have w := (mem_near.mp (u n)).sub sub
    exact mem_near.mpr (w.next (.inl d.symm) v)
  refine ⟨W,within,few,t,?_⟩
  intro x b m
  have us : A (x,b) ⊆ W := fun _ n => mem_biUnion.mpr ⟨_,m,n⟩
  exact offer ((g _ m).mono us)

end
end Voronoi.OffsetTests
