import Voronoi.Rounding.Offers
import Voronoi.Log.Minimax

/-!
# A common distribution for storage and all the outgoing lists
-/

namespace Voronoi.Rounding

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {φ : α → ι → ι}
variable {p : ι → ℝ} {w : α → ι → ℝ} {a b k n C D K : ℕ}

/-- The extra row pays for the total number of directed intervals. -/
def entry (n K : ℕ) (J : Plan φ B) : Option (α × ι) → ℝ
  | none => (J.total : ℝ) / (4*n)
  | some (x,t) => J.degree x t / (scale K : ℝ)

theorem mixture (h : LocalBudget φ B n K) (l : SmallAt φ B) (pn : 0 < n) :
    ∃ q ∈ stdSimplex ℝ (Plan φ B),
      (∑ J, q J * J.total) ≤ 4 * (n:ℝ) ∧
      ∀ x t, (∑ J, q J * J.degree x t) ≤ scale K := by
  have ps : 0 < (scale K : ℝ) := by unfold scale; positivity
  have p4 : 0 < 4 * (n:ℝ) := by positivity
  have test (u : Option (α × ι) → ℝ) (p : ∀ i, 0 ≤ u i) :
      ∃ J : Plan φ B, ∑ i, u i * entry n K J i ≤ 1 * ∑ i, u i := by
    let r : ℝ := u none / (4*n)
    let w := fun x t => u (some (x,t)) / (scale K : ℝ)
    obtain ⟨J,g⟩ := price_test (w:=w) (r:=r) h l
      (fun _ _ => div_nonneg (p _) ps.le) (div_nonneg (p _) p4.le)
    have rn : r * (4*n) = u none := div_mul_cancel₀ _ p4.ne'
    rw [rn] at g
    simp only [weightOf,w,mul_sum,mul_div_cancel₀ _ ps.ne'] at g
    refine ⟨J,?_⟩
    rw [one_mul,Fintype.sum_option,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp only [entry,← mul_div_assoc, mul_div_right_comm (u none) (J.total:ℝ),
      mul_div_right_comm (u (some _))]
    exact g
  obtain ⟨q,m,w⟩ := Balance.minimax (entry (φ:=φ) (B:=B) n K) 1 test
  refine ⟨q,m,?_,?_⟩
  · have z := w none
    simp only [entry,← mul_div_assoc,← sum_div] at z
    exact (div_le_one p4).mp z
  · intro x t
    have z := w (some (x,t))
    simp only [entry,← mul_div_assoc,← sum_div] at z
    exact (div_le_one ps).mp z

end
end Voronoi.Rounding
