import Voronoi.Shadow.Tests

/-!
# A quadratic loss in the coefficient for weak winners in arbitrary position
-/

namespace Voronoi.Shadow

open Finset Exponent Exponent.Count Nearest Arbitrary
open scoped Classical
noncomputable section

variable {α : Type} [LinearOrder α] {M U : Finset (Finset α)}
variable {m n d k : ℕ} {S T V : Finset α} {e : α × α}
open Germ
variable [Fintype α] {L : α → Site R3} {X : Finset α → R3} {c : α → Fin 4}

theorem TripleCost.four (g : TripleCost n d)
    (p : 1 ≤ Fintype.card α) (bound : Fintype.card α ≤ n)
    (lines : Distinct L) (test : Tested L M X c) :
    M.card ≤ (36*d)^2 * (support M).card := by
  rw [show 36*d = 9*(4*d) by ring]
  apply quartets test.size
  intro U u
  have b (a : Fin 4) : (faces U c a).card ≤ d*(support U).card := by
    obtain ⟨Y,h⟩ := project (tested_sub test u) a
    exact (g p bound L lines _ Y c h).trans (Nat.mul_le_mul_left _
      (card_le_card ((support_mono (filter_subset _ _)).trans supported)))
  calc
    _ ≤ _ := card_le_card (cover U c)
    _ ≤ ∑ a, (faces U c a).card := card_biUnion_le
    _ ≤ ∑ _ : Fin 4, d*(support U).card := sum_le_sum (fun a _ => b a)
    _ = _ := by simp [mul_assoc]

theorem TripleCost.weak (g : TripleCost n d) : TestCost n ((36*d)^2) := by
  intro β _ _ p u F l M X c t
  exact (g.four p u l t).trans (Nat.mul_le_mul_left _
    ((support_bound (M:=M) (fun S _ => subset_univ S)).trans_eq (by rw [card_univ])))

theorem TripleCost.large (g : TripleCost n d) (a : (36*d)^2 ≤ k) : TestCost n k := by
  intro β _ _ p u F l M X c t
  exact (g.weak p u F l M X c t).trans (Nat.mul_le_mul_right _ a)

end
end Voronoi.Shadow
