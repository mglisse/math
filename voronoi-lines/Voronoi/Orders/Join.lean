import Voronoi.Orders.Contract

/-!
# Paying once per occupied group, then within groups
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

/-- The order on the children is independent of the orders to be
chosen inside the individual groups. -/
def Layer (M : Finset (Finset α)) (z : Finset α → κ) (Y : ℕ) :=
  ∀ ⦃E : Finset (α × α)⦄ ⦃B : α × α → Finset κ⦄ ⦃P : α → Finset κ⦄,
    (∀ e ∈ E, B e ⊆ contract z (occurrences M) e) → Valid P (M.image z) →
    Charged E B P → mass E B ≤ Y * (E.card + weight P)

theorem layer (a : Estimate b m X X) (sm : M.card ≤ m)
    (test : Limit univ (contract z (occurrences M)) b D) : Layer M z (X*(D+1)) := by
  intro E B P sub v c
  have i : Inside E B (M.image z) :=
    fun e he => (sub _ he).trans (image_mono _ (filter_subset _ _))
  have g := a (card_image_le.trans sm) i v (test.sub (subset_univ _) sub) c
  exact g.trans (by nlinarith only [Nat.zero_le (X*D*E.card),Nat.zero_le (X*weight P)])

theorem narrow (a : (M.image z).card ≤ Y) : Layer M z Y := by
  intro E B P sub _ _
  calc
    _ ≤ ∑ _e ∈ E, Y := by
      exact sum_le_sum fun e he => (card_le_card ((sub _ he).trans
        (image_mono z (filter_subset _ _)))).trans a
    _ ≤ _ := by rw [sum_const,smul_eq_mul,mul_add,mul_comm E.card]; omega

theorem join (px : 1 ≤ X) (h : Layer M z Y)
    (a : ∀ j ∈ M.image z, Good (piece M z j) X) :
    Good M (X*(Y+1)) := by
  rcases M.eq_empty_or_nonempty with rfl|m
  · exact empty (Nat.succ_le_of_lt (by positivity))
  choose! v r using a
  refine ⟨together M z v,injective r,?_⟩
  intro ι _ _ φ E A P N s o sub c
  obtain ⟨u,g,eq⟩ := extend m s o
  have i : Inside E A univ := fun _ _ => subset_univ _
  have p : Valid P univ := fun _ => subset_univ _
  have outer := h (contracted s sub eq) (fun x => g.image (p x)) (c.contract g i p)
  have pay : weight (contract u P) ≤ weight P := sum_le_sum fun _ _ => card_image_le
  calc
    _ ≤ X * (mass E (contract u A) + weight P) := by
      rw [← g.mass i,← g.present_sum i,← g.weight p,← sum_add_distrib,mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [blocks_present]
      exact (r _ hj).2 _ (piece_sub z j s) (within_piece s o j) (inside sub eq j)
        ((c.in_block g i p j).sub (filter_subset _ _) fun _ _ => Subset.rfl)
    _ ≤ X * (Y * (E.card + weight P) + weight P) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (outer.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left pay _))) _)
    _ ≤ _ := by nlinarith only [Nat.zero_le (X*E.card)]

end
end Voronoi.Orders
