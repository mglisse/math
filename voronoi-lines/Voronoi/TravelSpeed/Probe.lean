import Voronoi.TravelSpeed.Normal

/-!
# Testing one more point on the unshared line
-/

namespace Voronoi.TravelSpeed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label}
variable {x y : S.label} {a b : Bool} {T D L A B r u v : ℝ} {Y Z N : R3}
variable {M R p q : ℝ}

theorem pointed (l : 0 ≤ L) (u : ℝ) : ∃ t : ℝ, |t| = L ∧ t*u = L* |u| := by
  rcases le_total 0 u with w|w
  · exact ⟨L,abs_of_nonneg l,by rw [abs_of_nonneg w]⟩
  exact ⟨-L,by rw [abs_neg,abs_of_nonneg l],by rw [abs_of_nonpos w,neg_mul,mul_neg]⟩

theorem travel_pos (h : Advance S i j x a) : 0 < |step S i j x| :=
  lt_of_lt_of_le (mul_pos (by norm_num) (S.positive_d _ h.first)) (ChordSpeed.large h)

theorem width (p : Base S T i x y) (g : Visit S T i j x) (h : Advance S i j x a) (v : ℝ)
    (w : |v| = |step S i j x|) :
    ‖(S.Q i y-S.Q j x)+v • (S.L y).u‖ ≤ 3* |step S i j x| := by
  have l := norm_sub_le_norm_sub_add_norm_sub (S.Q i y) (S.Q i x) (S.Q j x)
  rw [norm_sub_rev (S.Q i x),Travel.length] at l
  have m := norm_add_le (S.Q i y-S.Q j x) (v • (S.L y).u)
  rw [norm_smul,(S.L y).unit,mul_one,Real.norm_eq_abs,w] at m
  have q : ‖S.Q i y-S.Q i x‖ ≤ S.d i := p.diam
  linarith only [m,l,q,ChordSpeed.large h,S.positive_d _ g.first]

theorem probe (p : Base S T i x y) (g : Visit S T i j x) (h : Advance S i j x a) :
    2*S.r j* |inner ℝ (S.L y).u (normal S j x)| ≤ 9* |step S i j x| := by
  let L := |step S i j x|
  have pl : 0 < L := travel_pos h
  obtain ⟨v,w,t⟩ := pointed pl.le (inner ℝ (S.L y).u (normal S j x))
  have b := Aspect.test_shift g.last g.b y i v
  have c := pow_le_pow_left₀ (norm_nonneg _) (width p g h v w) 2
  have e : inner ℝ (normal S j x) (S.Q i y-S.Q j x) =
      inner ℝ (normal S j x) (S.Q i y-S.Q i x) := by
    rw [← sub_sub_sub_cancel_right (S.Q i y) (S.Q j x) (S.Q i x),Travel.travel,
      inner_sub_right,real_inner_smul_right,← real_inner_comm (normal S j x) (S.L x).u,
      normal_orth,mul_zero,sub_zero]
  rw [inner_add_right,e,real_inner_smul_right,← real_inner_comm (normal S j x) (S.L y).u,t] at b
  apply le_of_mul_le_mul_right _ pl
  dsimp only [L] at *
  linarith only [b,c,mul_nonneg (S.positive_r _ g.last).le (pressure p g)]

end
end Voronoi.TravelSpeed
