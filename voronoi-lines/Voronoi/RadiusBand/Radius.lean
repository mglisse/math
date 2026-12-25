import Voronoi.RadiusBand.Samples

/-!
# Counting uncolored exact marks in one band
-/

namespace Voronoi.RadiusBand

open Finset Exponent Exponent.Count Nearest Budget ContactOrder Tier Towers
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {f g : ℕ → ℕ} {b k d n h : ℕ} {R : ℝ}

theorem radius :
    ∃ C : ℕ, ∀ n : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α],
      1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ (A : α → Site R3), Skew A → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ R : ℝ, 0 < R → ∀ M : Finset (Finset α), (∀ i ∈ M, InRange A k R i) →
        M.card ≤ (support M).card * 2^((logStar n+2)^C) := by
  obtain ⟨f,s,c⟩ := samples none
  obtain ⟨g,b,y⟩ := cover ((Rate.const 256).mul (s.input levels_room))
  obtain ⟨C,m⟩ := LocalCosts.single b
  refine ⟨C,?_⟩
  intro n α _ _ a l A sk k pk cap R r M t
  obtain ⟨U,sub,count,h,w⟩ := retain sk cap t
  let S : Sample R3 := ⟨α,a,A,sk,k,pk,cap,U,h⟩
  have e : U.card ≤ (support U).card * f (levels (Fintype.card α)) := c S r w
  have v := e.trans (Nat.mul_le_mul_right _ (card_le_card (support_mono sub)))
  refine count.trans ((Nat.mul_le_mul_left 256 v).trans ?_)
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ ((y l).trans (m n))

end
end Voronoi.RadiusBand
