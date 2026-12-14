import Voronoi.Anchors.Return

/-!
# The returning foot points forward
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B : ℝ} {a : Finset S.label → ℝ}

open Height

def Front (η : ℝ) (N : R3) (S : Sample R3 χ) (j : Finset S.label) :=
  ∃ x ∈ j, 8*η*S.d j ≤ inner ℝ (S.T N j) (S.Q j x)

variable (p : Margin δ c ε η K) (d : Scene δ ε H N S) (a₀ : Away S N c)
include p d a₀

theorem advance (hi : i ∈ S.M) (hx : x ∈ i) (hj : j ∈ S.M) (gx : x ∈ j)
    (gap : K*β S N i < β S N j) (far : δ*‖S.W N j‖ ≤ ‖S.Q j x‖) :
    Front η N S j := by
  obtain ⟨y,hy,z⟩ := d.mark i hi
  have small := z j hj
  have low := low_return p d a₀ hi hx hj gx hy small gap
  have pen := (p.penalty (S.positive_d j hj) (a₀ j hj) far (norm_nonneg _) small).1
  have cost : -inner ℝ (S.T N j) (S.Q i y) ≤ η*S.d j := by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [a₀.unit p.pc hj,one_mul]
    exact small.trans (mul_le_mul_of_nonneg_right p.tiny (S.positive_d j hj).le)
  have w := a₀.pos p.pc hj
  have b := support hj gx i y N w
  rw [inner_sub_right] at b
  refine ⟨x,gx,le_of_mul_le_mul_left ?_ w⟩
  linarith only [low,pen,b,mul_le_mul_of_nonneg_left cost w.le,
    mul_pos (mul_pos w p.pos) (S.positive_d j hj)]

theorem large_contact (hj : j ∈ S.M) (bad : ¬ Early δ K N S j) :
    Front η N S j ∧ ‖S.W N j‖ ≤ 2/δ*S.d j := by
  unfold Early at bad
  push Not at bad
  obtain ⟨i,hi,gap,x,hx,gx,far⟩ := bad
  refine ⟨advance p d a₀ hi hx hj gx gap far.le,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ p.pd,mul_comm]
  exact far.le.trans (d.mark.bound d.small hj gx)

end
end Voronoi.Anchors
