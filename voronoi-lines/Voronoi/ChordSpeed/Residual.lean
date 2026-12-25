import Voronoi.ChordSpeed.Sum

/-!
# Comparison with travel along the second line
-/

namespace Voronoi.ChordSpeed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label}
variable {x y : S.label} {a b : Bool} {T D L A B r u v : ℝ} {Y Z N : R3}

theorem shifted (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) :
    S.Q j y-S.Q j x =
      (S.Q i y-S.Q i x + step S i j x • ((S.L y).u-(S.L x).u)) +
        (step S i j y-step S i j x) • (S.L y).u := by
  rw [smul_sub,sub_smul,← Travel.travel,← Travel.travel]
  abel

theorem error (t : Travel.Thin S T) (p : Out S T i j x y) :
    ‖S.Q i y-S.Q i x + step S i j x • ((S.L y).u-(S.L x).u)‖ ≤ 9*S.d i := by
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs]
  have z := (mul_le_mul_of_nonneg_right p.small (norm_nonneg _)).trans
    (t.lines _ p.left.first _ p.right.a _ p.left.a)
  linarith only [z,Aspect.span p.left.first p.left.a p.right.a]

theorem Out.bound (t : Travel.Thin S T) (p : Out S T i j x y) :
    |step S i j y|+|step S i j x| ≤ span S j x y+9*S.d i := by
  rw [← p.sum,← Real.norm_eq_abs,← mul_one ‖_‖,← (S.L y).unit,← norm_smul]
  unfold span
  rw [shifted S i j x y]
  refine le_trans ?_ (add_le_add (le_refl _) (error t p))
  simpa only [add_sub_cancel_left] using norm_sub_le
    ((S.Q i y-S.Q i x + step S i j x • ((S.L y).u-(S.L x).u)) +
      (step S i j y-step S i j x) • (S.L y).u)
    (S.Q i y-S.Q i x + step S i j x • ((S.L y).u-(S.L x).u))

theorem Out.grew (t : Travel.Thin S T) (p : Out S T i j x y) : 1000000*S.d i ≤ span S j x y := by
  linarith only [p.bound t,p.large,p.symm.large,S.positive_d _ p.left.first]

end
end Voronoi.ChordSpeed
