import Voronoi.Anchors.Forward

/-!
# Excluding much larger diameters beyond the returning foot
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B : ℝ} {a : Finset S.label → ℝ}

theorem ray {T T' Q R : R3} {u : ℝ} (pos : 0 < η) (pu : 0 < u)
    (unit : ‖T‖ = 1) (unit' : ‖T'‖ = 1) (angle : ‖T'-T‖ ≤ η)
    (cost : 8*η*u ≤ inner ℝ T Q) (bound : ‖Q‖ ≤ 2*u) (near : ‖R‖ ≤ η*u) :
    ‖R‖ ≤ ‖Q‖ ∧ inner ℝ T (Q-R) ≤ 3*u ∧ 5*η*u ≤ inner ℝ T' (Q-R) := by
  have high := real_inner_le_norm T Q
  rw [unit,one_mul] at high
  have one := abs_real_inner_le_norm T R
  rw [unit,one_mul] at one
  have two := Pressure.bracket_error T T' Q R unit'
  have small : ‖T'-T‖*‖Q‖ ≤ 2*η*u := by
    linarith only [mul_le_mul angle bound (norm_nonneg Q) pos.le]
  refine ⟨by linarith only [cost,high,near,mul_pos pos pu],?_,?_⟩
  · rw [inner_sub_right]
    linarith only [(abs_le.mp one).1,near,high,bound,cost,pu]
  · linarith only [(abs_le.mp two).1,cost,small,near]

/-- At the next center the same physical point must stay outside the
open ball. There need not be a common label. -/
theorem ceiling (hi : i ∈ S.M) (hx : x ∈ i) (hj : j ∈ S.M) (hy : y ∈ j)
    (a : 0 < S.Z N i) (b : 0 < S.Z N j)
    (le : ‖S.Q j y‖ ≤ ‖S.Q i x‖) :
    β S N j*inner ℝ (S.T N j) (S.Q i x-S.Q j y) ≤
      β S N i*inner ℝ (S.T N i) (S.Q i x-S.Q j y) +
      (S.Z N j)⁻¹*‖S.Q i x‖^2/2 := by
  have bound := Pressure.height _ _ _ _ N _ _ a b
    (Sample.viewing a) (Sample.viewing b) (Sample.ball hi hx j y) (Sample.ball hj hy i x)
  rw [inner_sub_left,Sample.split_view,Sample.split_view,real_inner_smul_left,real_inner_smul_left] at bound
  linarith only [bound,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) le 2) (inv_pos.mpr a).le,
    mul_nonneg (inv_pos.mpr b).le (sq_nonneg ‖S.Q j y‖)]

theorem barrier (p : Margin δ c ε η K) (d : Scene δ ε H N S) (a₀ : Away S N c)
    (hi : i ∈ S.M) (hj : j ∈ S.M) (f : Front η N S i)
    (angle : ‖S.T N j-S.T N i‖ ≤ η) (gap : K*β S N i < β S N j) :
    S.d j ≤ K*S.d i := by
  obtain ⟨x,hx,front⟩ := f
  obtain ⟨y,hy,r⟩ := d.mark j hj
  have pd := S.positive_d i hi
  have q := d.mark.bound d.small hi hx
  obtain ⟨le,u,v⟩ := ray p.pos pd (a₀.unit p.pc hi) (a₀.unit p.pc hj) angle front q
    ((r i hi).trans (mul_le_mul_of_nonneg_right p.tiny pd.le))
  have b := d.alt hj
  have e := ceiling hi hx hj hy (d.alt hi) b le
  have e' := mul_le_mul_of_nonneg_left e b.le
  rw [mul_add,← mul_div_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
    wsize b,mul_inv_cancel₀ b.ne'] at e'
  have pi : 0 < β S N i := div_pos (a₀.pos p.pc hi) (d.alt hi)
  have pj : 0 < β S N j := div_pos (a₀.pos p.pc hj) b
  have price := mul_lt_mul_of_pos_left (p.small pj gap) b
  rw [← mul_assoc _ η,show S.Z N j*η*β S N j = η*‖S.W N j‖ by
    rw [mul_comm _ η,mul_assoc,wsize b]] at price
  by_contra! big
  have pay : 16*S.d i < η*‖S.W N j‖ := (p.gain big).trans_le
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (a₀ _ hj) p.pos.le)
  linarith only [e',mul_le_mul_of_nonneg_left u (mul_pos b pi).le,
    mul_le_mul_of_nonneg_left v (a₀.pos p.pc hj).le,
    mul_lt_mul_of_pos_right pay pd,mul_lt_mul_of_pos_right price pd,
    pow_le_pow_left₀ (norm_nonneg _) q 2,sq_nonneg (S.d i)]

end
end Voronoi.Anchors
