import Voronoi.Links.Star

/-!
# Quartets with at least one light face
-/

namespace Voronoi.Links

open Finset Filter Exponent Exponent.Count Nearest Arbitrary Shadow Germ
open scoped Classical Topology
noncomputable section

variable {α : Type} [LinearOrder α] [Fintype α] {L : α → Site R3}
variable {M U F G : Finset (Finset α)} {S T W : Finset α}
variable {X : Finset α → R3} {c : α → Fin 4} {e : α × α} {i j k l : α}
variable {n m d r s p h : ℕ} {f : ℕ → ℕ}

theorem Light.weight (g : Light M F d) (four : ∀ W ∈ M, W.card = 4) :
    ∑ T ∈ F, (star M T).card ≤ d*∑ e ∈ support M, (link M e).card := by
  have low : (∑ T ∈ F, (star M T).card) =
      ∑ h ∈ range M.card, (F.filter fun T => h < (star M T).card).card := by
    rw [layers F (fun T => (star M T).card)]
    exact sum_congr rfl fun _ _ => (min_eq_right (card_filter_le _ _)).symm
  rw [low]
  refine (sum_le_sum (fun h _ => g.layer four h)).trans ?_
  rw [← mul_sum,layers (support M) (fun e => (link M e).card)]
  exact Nat.mul_le_mul_left _ (sum_le_sum fun _ _ => min_le_right _ _)

theorem Light.all_stars (g : Light M F d) (four : ∀ W ∈ M, W.card = 4) :
    (F.biUnion (star M)).card ≤ 9*d*(triples M).card := by
  exact ((stars_le _ _).trans ((g.weight four).trans
    (Nat.mul_le_mul_left _ (total M)))).trans_eq (by ring)

theorem together (g : Light M F d) (four : ∀ W ∈ M, W.card = 4)
    (part : α × α → Finset (Finset α))
    (cover : M ⊆ F.biUnion (star M) ∪ (support M).biUnion part)
    (cost : ∀ e ∈ support M, (part e).card ≤ (link M e).card * p) :
    M.card ≤ 9*(d+p)*(triples M).card := by
  have u := card_biUnion_le.trans (sum_le_sum cost)
  rw [← sum_mul] at u
  exact (((card_le_card cover).trans (card_union_le _ _)).trans
    (Nat.add_le_add (g.all_stars four)
      (u.trans (Nat.mul_le_mul_right _ (total M))))).trans_eq (by ring)

end
end Voronoi.Links
