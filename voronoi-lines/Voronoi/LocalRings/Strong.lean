import Voronoi.LocalRings.Pair

/-!
# A single exponential for marks under a local geometric test
-/

namespace Voronoi.LocalRings

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space LocalGrid Exponent.Count
open scoped Classical
noncomputable section


open Tier (Rate)
open Towers (logStar)

/-- For each choice of upper bounds on the packing numbers, length and
density, one exponent suffices for all heights and all admissible data. -/
theorem per_pair {D m b C : ℕ → ℕ} (a : Rate .height 0 D) (l : Rate .height 0 m)
    (w : Rate .height 0 b) (y : Rate .height 1 C) :
    ∃ c : ℕ, ∀ (h : ℕ) {α ι : Type} [LinearOrder ι] [Nonempty ι] [Fintype α] [Fintype ι]
      {E : Type} [MetricSpace E] {p : α → ι → E} {A : α × α → Finset ι}
      {K G₀ : ℝ} {k : ℕ}, 1 ≤ K → Packing (E × ℝ) (8*K+2) (D h) →
      1 < G₀ → Packing (E × ℝ) (8*(K*G₀)+2) (m h) → PairUnique p A →
      Comparable p A K → 0 < b h → Geometric p A (D h*2) (b h) (C h) G₀ →
      Fintype.card α ≤ 2^h → Fintype.card ι ≤ 2^h →
      ∀ {U : Finset (α × α)}, (∀ e, (A e).Nonempty → e ∈ U) → Small A → k ≤ 2 →
      ∀ M : Finset (Finset α), (∀ S ∈ M, S.card = k+2 ∧ ∃ t, Flow.Complete A S t) →
        M.card ≤ U.card * 2^((logStar h+2)^c) := by
  obtain ⟨c,q⟩ := LocalCosts.per_pair a l w y
  refine ⟨c,?_⟩
  intro h α ι _ _ _ _ E _ p A K G₀ k k0 pack o pk data cmp b0 test size card U sub small k2 M full
  exact (paired_of_unique (logStar (3*h)) k0 pack o pk data cmp b0 test size card sub small k2 M full).trans
    (Nat.mul_le_mul_left _ (q h))

end
end Voronoi.LocalRings
