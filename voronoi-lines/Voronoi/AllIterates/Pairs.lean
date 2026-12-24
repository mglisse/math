import Voronoi.AllIterates.Combined

/-!
# Counting by the number of supporting pairs
-/

namespace Voronoi.AllIterates

open Finset Exponent Exponent.Count Nearest Arbitrary Budget Repetition Agreement
open scoped Classical
noncomputable section

variable {r n j h k d : ℕ} {f g : ℕ → ℕ}

theorem per_pair (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ L : α → Site R3, Skew L → ∀ k, 1 ≤ k → k ≤ 2 → ∀ M, Family L M k →
        (M.card : ℝ) ≤ C * (support M).card * lineLog r n := by
  obtain ⟨d,a,t⟩ := tested (r+1)
  obtain ⟨C,p,b⟩ := Ranges.absorb
    ((Bound.const 256).mul (a.add (((Bound.const 36).mul a).pow 2)))
  refine ⟨C,by positivity,?_⟩
  intro n hn α _ _ h l L v k l₁ l₂ M m
  have w := (Shadow.TripleCost.exact (t n) h l v m l₁ l₂).trans
    (Nat.mul_le_mul_right _ (b n hn))
  calc
    _ ≤ (C : ℝ) * (support M).card * steps r n := by
      exact_mod_cast w.trans_eq (mul_right_comm ..)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Ranges.real_bound r hn) (by positivity)

end
end Voronoi.AllIterates
