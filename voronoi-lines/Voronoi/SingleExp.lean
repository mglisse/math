import Voronoi.SingleExp.Samples

/-!
# A uniform single exponential bound in the iterated logarithm

The graph tests compare rounds on edges that share an endpoint.
A separate spatial frame on each small set of incident edges suffices.
-/

namespace Voronoi

open Finset Exponent Exponent.Count Nearest Budget Arbitrary Towers Tier

/-- For arbitrary affine lines in Euclidean three-space the combined
number of connected features, minimizing line memberships and directed
closure incidences is at most quadratic times a single exponential
in a fixed power of the iterated logarithm. -/
theorem line_voronoi_single_exp :
    ∃ C : ℕ, ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      (lineDiagram L).ncard + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        L.card^2 * 2^((Towers.logStar L.card+2)^C) := by
  obtain ⟨K,_,h⟩ := Shadow.transfer
  obtain ⟨d,b,t⟩ := SingleExp.tested
  obtain ⟨C,y⟩ := LocalCosts.single ((Rate.const K).mul ((b.add (.const 1)).pow 2))
  refine ⟨C,?_⟩
  intro L l m
  obtain ⟨x,v,z,w⟩ := h L l m _ (t L.card)
  exact ⟨x,v,z,w.trans ((Nat.mul_le_mul_right _ (y L.card)).trans_eq (mul_comm ..))⟩

namespace SingleExp

/-- Each distinct supporting pair contributes the same bound on average
for the exact triples and for the exact four-element sets. -/
theorem per_pair :
    ∃ C : ℕ, ∀ n : ℕ,
      ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ L : α → Site R3, Skew L → ∀ k, 1 ≤ k → k ≤ 2 → ∀ M, Family L M k →
        M.card ≤ (support M).card * 2^((logStar n+2)^C) := by
  obtain ⟨d,a,t⟩ := SingleExp.tested
  obtain ⟨C,b⟩ := LocalCosts.single ((Rate.const 256).mul (a.add (((Rate.const 36).mul a).pow 2)))
  refine ⟨C,?_⟩
  intro n α _ _ h l L v k l₁ l₂ M m
  exact (Shadow.TripleCost.exact (t n) h l v m l₁ l₂).trans
    ((Nat.mul_le_mul_right _ (b n)).trans_eq (mul_comm ..))

end SingleExp
end Voronoi
