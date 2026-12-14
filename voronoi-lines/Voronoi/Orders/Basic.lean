import Voronoi.Timeline.Estimate
import Voronoi.Exponent.MarkTrace

/-!
# Ordering marks for the separated occurrence estimate
-/

namespace Voronoi.Orders

open Finset Timeline Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable [LinearOrder κ] {M N : Finset (Finset α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {E : Finset (α × α)} {T : Finset ι}
variable {r g : Finset α → ℕ} {φ : Finset α → ι} {z : Finset α → κ}
variable {b c X Y Z D m n k a : ℕ}

/-- A score may have unused ranks. Changes of time preserving strict
comparisons between the scores preserve all the estimates we ask for. -/
def Respects (M : Finset (Finset α)) (r : Finset α → ℕ) (φ : Finset α → ι) :=
  ∀ i ∈ M, ∀ j ∈ M, r i < r j → φ i < φ j

def Suitable (M : Finset (Finset α)) (r : Finset α → ℕ) (X : ℕ) : Prop :=
  Set.InjOn r (↑M : Set (Finset α)) ∧
  ∀ ⦃ι : Type⦄ [Fintype ι] [LinearOrder ι] ⦃φ : Finset α → ι⦄
    ⦃E : Finset (α × α)⦄ ⦃A : α × α → Finset ι⦄ ⦃P : α → Finset ι⦄,
    ∀ N ⊆ M, Respects N r φ → (∀ e ∈ E, A e ⊆ contract φ (occurrences N) e) → Charged E A P →
    mass E A ≤ X * (E.card + weight P)

def Good (M : Finset (Finset α)) (X : ℕ) : Prop := ∃ r, Suitable M r X

theorem Good.grow (h : Good M X) (p : X ≤ Y) : Good M Y := by
  obtain ⟨r,i,f⟩ := h
  refine ⟨r,i,?_⟩
  intro ι _ _ φ E A P N s o a c
  exact (f N s o a c).trans (Nat.mul_le_mul_right _ p)

theorem Good.sub (h : Good M X) (p : N ⊆ M) : Good N X := by
  obtain ⟨r,i,f⟩ := h
  refine ⟨r,i.mono p,?_⟩
  intro ι _ _ φ E A P U s o a c
  exact f U (s.trans p) o a c

/-- A terminal class may have many marks at a single center.
If each pair occurs at most once, any order suffices. -/
theorem one_per_pair (q : ∀ e, (occurrences M e).card ≤ 1) : Good M 1 := by
  let f := Fintype.equivFin (Finset α)
  refine ⟨fun i => (f i).val,fun _ _ _ _ h => f.injective (Fin.ext h),?_⟩
  intro ι _ _ φ E A P N s _ a _
  calc
    _ ≤ ∑ _e ∈ E, 1 := by
      refine sum_le_sum fun e he => (card_le_card (a e he)).trans ?_
      exact card_image_le.trans ((card_le_card (filter_subset_filter _ s)).trans (q e))
    _ ≤ _ := by simp

theorem few (q : M.card ≤ 1) : Good M 1 := by
  refine ⟨fun _ => 0,fun _ a _ b _ => card_le_one.mp q _ a _ b,?_⟩
  intro ι _ _ φ E A P N s _ a _
  calc
    _ ≤ ∑ _e ∈ E, 1 := by
      exact sum_le_sum fun e he => (card_le_card (a e he)).trans
        (card_image_le.trans ((card_filter_le _ _).trans ((card_le_card s).trans q)))
    _ ≤ _ := by simp

theorem empty (p : 1 ≤ X) : Good (∅ : Finset (Finset α)) X :=
  (few (by simp)).grow p

end
end Voronoi.Orders
