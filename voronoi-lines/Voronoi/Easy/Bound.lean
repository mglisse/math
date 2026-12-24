import Voronoi.Easy.Shadows

/-!
# Counting tested isolated quartets at the cost of the triples they use
-/

namespace Voronoi.Easy

open Finset Exponent Exponent.Count Nearest Arbitrary Shadow Germ Bisectors Links
open scoped Classical
noncomputable section

variable {α : Type} {L : α → Site R3} {S T W : Finset α} {i j k l : α}
variable {Y : R3} {d h : ℝ} {a b x y : Site R3}
variable [LinearOrder α] [Fintype α] {M F G : Finset (Finset α)}
variable {X : Finset α → R3} {c : α → Fin 4} {e : α × α}
variable {n m r s p D : ℕ} {f : ℕ → ℕ}

open Agreement

def QuartetCost (n D : ℕ) :=
  ∀ ⦃α : Type⦄ [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α → Fintype.card α ≤ n →
    ∀ L : α → Site R3, Arbitrary.Distinct L → ∀ M X c,
      Tested L M X c → IsolatedAt L M X → M.card ≤ D*(support M).card

theorem all_faces (g : TripleCost n D) (p : 1 ≤ Fintype.card α) (a : Fintype.card α ≤ n)
    (l : Arbitrary.Distinct L) (h : Tested L M X c) :
    (triples M).card ≤ 4*D*(support M).card := by
  have b (i : Fin 4) : (faces M c i).card ≤ D*(support M).card := by
    obtain ⟨Y,t⟩ := Shadow.project h i
    exact (g p a L l _ Y c t).trans (Nat.mul_le_mul_left _
      (card_le_card ((support_mono (filter_subset _ _)).trans supported)))
  exact (((card_le_card (Shadow.cover M c)).trans card_biUnion_le).trans
    (sum_le_card_nsmul _ _ _ (fun i _ => b i))).trans_eq (by simp [mul_assoc])

theorem relative (r : ℕ) :
    ∃ f, Bound r f ∧ ∀ n : ℕ, ∀ {α : Type} [LinearOrder α] [Fintype α],
      Fintype.card α ≤ n → ∀ L : α → Site R3, Arbitrary.Distinct L →
      ∀ M X c, Tested L M X c → IsolatedAt L M X →
        M.card ≤ f n*(triples M).card := by
  obtain ⟨f,b,h⟩ := Links.reduce r
  obtain ⟨g,u,t⟩ := allowance r
  refine ⟨_,(Bound.const 9).mul (u.add b),?_⟩
  intro n α _ _ a L l M X c m iso
  exact h n a L M X c m iso _ _ (t n a L l M X c m) (assigned m.size L X)

theorem quartets (r : ℕ) :
    ∃ f, Bound r f ∧ ∀ n D, TripleCost n D → QuartetCost n (D*f n) := by
  obtain ⟨f,b,t⟩ := relative r
  refine ⟨_,(Bound.const 4).mul b,?_⟩
  intro n D g α _ _ p a L l M X c m iso
  exact ((t n a L l M X c m iso).trans
    (Nat.mul_le_mul_left _ (all_faces g p a l m))).trans_eq (by ring)

end
end Voronoi.Easy
