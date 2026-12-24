import Voronoi.Ranges.Logs
import Voronoi.Breadth.Count

/-!
# A distant contact avoids the origin estimate altogether

This applies directly to the four contacts used for a kinetic flip.
Only the number of supporting pairs enters the bound.
-/

namespace Voronoi.Ranges

open Exponent.Budget Repetition Agreement
noncomputable section

variable {r n m j h k d : ℕ} {f g : ℕ → ℕ}

open Exponent Exponent.Count Nearest Arbitrary

theorem breadth (r : ℕ) {τ : ℝ} (pt : 0 < τ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ A : Finset (Finset α), (∀ i ∈ A, Breadth.Eligible L τ k i) →
      (A.card : ℝ) ≤ C * (support A).card * lineLog r (Fintype.card α) := by
  obtain ⟨V,pv⟩ := Interleave.motion none (r+1)
  obtain ⟨P,pz⟩ := Interleave.angles none
  obtain ⟨f,s,t⟩ := Breadth.all_breadths_at V P (pv _) (pz _) pt
  obtain ⟨C,c,b⟩ := absorb ((Bound.const 256).mul s)
  refine ⟨C,by positivity,?_⟩
  intro α _ _ n L sk k pk cap A h
  have g := Breadth.pay (f:=f) t n L sk k pk cap A h
  have w := g.trans (Nat.mul_le_mul_right _ (b _ n))
  calc
    _ ≤ (C : ℝ) * (support A).card * steps r (Fintype.card α) := by
      exact_mod_cast w.trans_eq (mul_right_comm ..)
    _ ≤ _ := mul_le_mul_of_nonneg_left (real_bound r n) (by positivity)

end
end Voronoi.Ranges
