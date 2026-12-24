import Voronoi.OneBand.Count

/-!
# An iterated logarithm for exact triples and quartets in one radius band
-/

namespace Voronoi.OneBand

open Finset Exponent Exponent.Count Nearest Budget ContactOrder
open scoped Classical
noncomputable section

open Endpoint Timeline
variable {χ : Option ℕ} {J b k n q m d L : ℕ}
variable {S : Sample R3 χ} {f : ℕ → ℕ}

/-- Only the number of supporting pairs actually used is charged. -/
theorem radius (J : ℕ) :
    ∃ C : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
      ∀ (A : α → Site R3), Skew A → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ R : ℝ, 0 < R → ∀ M : Finset (Finset α), (∀ i ∈ M, InRange A k R i) →
        M.card ≤ C * (Agreement.steps J (Fintype.card α) + 1) * (support M).card := by
  obtain ⟨C,c⟩ := tested none J
  refine ⟨256*C,?_⟩
  intro α _ _ n A sk k pk cap R r M g
  obtain ⟨U,sub,count,a,h⟩ := retain sk cap g
  let S : Sample R3 := ⟨α,n,A,sk,k,pk,cap,U,a⟩
  have p : band (S.scaled r) := by
    intro i hi
    rw [S.scaled_r]
    exact ⟨(one_le_div r).mpr (h i hi).1,(div_le_iff₀ r).mpr (h i hi).2⟩
  have e : U.card ≤ (support U).card * (C * (Agreement.steps J (Fintype.card α) + 1)) := c _ p
  have v := e.trans (Nat.mul_le_mul_right _ (card_le_card (support_mono sub)))
  exact count.trans ((Nat.mul_le_mul_left 256 v).trans_eq (by ring))

end
end Voronoi.OneBand
