import Voronoi.LogStar.Samples

/-!
# A uniform double exponential bound in the iterated logarithm

The proof selects separated observations directly in the spatial
traversal. The expensive preliminary selection for moving contacts
uses only a polynomial number of blocks in the tower height.
-/

namespace Voronoi

open Finset Exponent Exponent.Count Nearest Budget Arbitrary Towers Tier

/-- For arbitrary affine lines in Euclidean three-space the combined
number of connected features, minimizing line memberships and directed
closure incidences is at most quadratic times a double exponential
in a fixed power of the iterated logarithm. -/
theorem line_voronoi_two_exp :
    ∃ C : ℕ, ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      (lineDiagram L).ncard + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        L.card^2 * 2^2^((Towers.logStar L.card+2)^C) := by
  obtain ⟨K,_,h⟩ := Shadow.transfer
  obtain ⟨d,b,t⟩ := LogStar.tested
  obtain ⟨C,y⟩ := ((Rate.const K).mul ((b.add (.const 1)).pow 2)).two
  refine ⟨C,?_⟩
  intro L l m
  obtain ⟨x,v,z,w⟩ := h L l m _ (t L.card)
  exact ⟨x,v,z,w.trans ((Nat.mul_le_mul_right _ (y L.card)).trans_eq (mul_comm ..))⟩

namespace TwoExp

/-- Each distinct supporting pair contributes the same bound on average
for the exact triples and for the exact four-element sets. -/
theorem per_pair :
    ∃ C : ℕ, ∀ n : ℕ,
      ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ L : α → Site R3, Skew L → ∀ k, 1 ≤ k → k ≤ 2 → ∀ M, Family L M k →
        M.card ≤ (support M).card * 2^2^((logStar n+2)^C) := by
  obtain ⟨d,a,t⟩ := LogStar.tested
  obtain ⟨C,b⟩ := ((Rate.const 256).mul (a.add (((Rate.const 36).mul a).pow 2))).two
  refine ⟨C,?_⟩
  intro n α _ _ h l L v k l₁ l₂ M m
  exact (Shadow.TripleCost.exact (t n) h l v m l₁ l₂).trans
    ((Nat.mul_le_mul_right _ (b n)).trans_eq (mul_comm ..))

end TwoExp
end Voronoi
