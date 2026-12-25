import Voronoi.Breadth.Order
import Voronoi.Guard.Cap

/-!
# Comparing the angular spread with a change of normal
-/

namespace Voronoi.TransverseCap

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Transverse Nearby Breadth
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O P Q U V X Y Z : R3} {a b c d t r s ε η δ θ J H A B C D E K M R : ℝ}
variable {n m q : ℕ} {F : Finset (Finset S.label)} {w : Finset S.label → ℝ}

/-- A direction observed at a sibling contact can be used to
measure the same change of normal if both offsets are small. -/
theorem ratio (pa : 0 ≤ a) (pd : 0 < d) (pr : 0 < r) (ps : 0 < s)
    (pc : 0 < c) (tiny : c ≤ 1/2) (low : 200 ≤ c*c*C) (left : R ≤ r) (right : R ≤ s)
    (near : r*b ≤ d) (first : a ≤ b+t) (last : t ≤ b+a)
    (large : C*d < R*a) : b ≤ c*a ∧ t ≤ 2*a ∧ d ≤ r*t ∧ 100*d ≤ c*c*s*t := by
  have u : 200 ≤ c*C := by
    have e : 0 < c*C := pos_of_mul_pos_right (by rw [← mul_assoc]; linarith only [low] :
      0 < c*(c*C)) pc.le
    linarith only [mul_le_mul_of_nonneg_right tiny e.le,low]
  have hi : C*d ≤ r*a := large.le.trans (mul_le_mul_of_nonneg_right left pa)
  have cut : 200*d ≤ r*(c*a) := by
    linarith only [mul_le_mul_of_nonneg_right u pd.le,mul_le_mul_of_nonneg_left hi pc.le]
  have small : b ≤ c*a := le_of_mul_le_mul_left (by linarith only [near,cut,pd]) pr
  have f : a ≤ 2*t := by linarith only [first,small,mul_le_mul_of_nonneg_right tiny pa]
  refine ⟨small,by linarith only [last,small,pa,mul_le_mul_of_nonneg_right tiny pa],?_,?_⟩
  · linarith only [cut,pd,mul_le_mul_of_nonneg_left f pr.le,
      mul_le_mul_of_nonneg_right tiny (mul_nonneg pr.le pa)]
  have he : C*d ≤ s*a := large.le.trans (mul_le_mul_of_nonneg_right right pa)
  linarith only [mul_le_mul_of_nonneg_right low pd.le,
    mul_le_mul_of_nonneg_left he (mul_pos pc pc).le,
    mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ c*c*s)]

theorem constants (p : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 1 ≤ C ∧ 200 ≤ c*c*C ∧ 10*A*c ≤ 1 := by
  let c := min (1/2) (1/(10*A))
  have a : 0 < c := by unfold c; positivity
  have b : c ≤ 1/2 := min_le_left _ _
  refine ⟨c,200/(c*c),a,b,?_,(mul_div_cancel₀ _ (by positivity : c*c ≠ 0)).ge,
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)⟩
  exact (le_div_iff₀ (by positivity)).mpr (by linarith only [mul_self_le_mul_self a.le b])

end
end Voronoi.TransverseCap
