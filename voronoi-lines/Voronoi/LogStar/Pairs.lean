import Voronoi.LogStar.Combined

/-!
# Counting by the number of supporting pairs
-/

namespace Voronoi.LogStar

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {r n j h k d : ℕ} {f g : ℕ → ℕ}
open Arbitrary Repetition Towers Tier

theorem per_pair :
    ∃ C : ℕ, ∀ n : ℕ,
      ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ L : α → Site R3, Skew L → ∀ k, 1 ≤ k → k ≤ 2 → ∀ M, Family L M k →
        M.card ≤ (support M).card * 2^2^2^(C*(logStar n+1)) := by
  obtain ⟨d,a,t⟩ := tested
  obtain ⟨C,b⟩ := ((Rate.const 256).mul (a.add (((Rate.const 36).mul a).pow 2))).relax.triple
  refine ⟨C,?_⟩
  intro n α _ _ h l L v k l₁ l₂ M m
  exact (Shadow.TripleCost.exact (t n) h l v m l₁ l₂).trans
    ((Nat.mul_le_mul_right _ (b n)).trans_eq (mul_comm ..))

end
end Voronoi.LogStar
