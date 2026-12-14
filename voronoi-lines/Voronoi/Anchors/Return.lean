import Voronoi.Anchors.Power

/-!
# The altitude of the returning contact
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

variable (p : Margin δ c ε η K) (d : Scene δ ε H N S) (a₀ : Away S N c)
include p d a₀

/-- Use the smaller of the two diameter bounds on the base of the
returning line. This works whichever center has the larger diameter. -/
theorem altitude (hi : i ∈ S.M) (hx : x ∈ i) (hj : j ∈ S.M) (gx : x ∈ j)
    (hy : y ∈ i) (near : ‖S.Q i y‖ ≤ ε*S.d j) :
    c*(z N (S.Q j x)-z N (S.Q i y)) ≤ 11*β S N i*S.d j := by
  have b := d.mark.bound d.small hi hx
  have u := d.mark.bound d.small hj gx
  have v := near.trans (mul_le_of_le_one_left (S.positive_d j hj).le d.small)
  have f : ‖(S.L x).p‖ ≤ 2*S.d i := ((S.L x).sizes _).1.trans b
  have g : ‖(S.L x).p‖ ≤ 2*S.d j := ((S.L x).sizes _).1.trans u
  have e := norm_nonneg (S.L x).p
  have cost : ‖(S.L x).p‖^2 ≤ 4*S.d i*S.d j := by
    linarith only [mul_le_mul f g e (e.trans f)]
  have w := norm_nonneg (S.W N i)
  have h : S.Z N i*(z N (S.Q j x)-z N (S.Q i y)) ≤
      5*‖S.W N i‖*S.d j+6*S.d i*S.d j := by
    linarith only [base_point hi hy x N,from_base d.vertical (d.alt hi) x j,cost,
      mul_le_mul_of_nonneg_left (add_le_add g v) w,
      mul_le_mul u (add_le_add b (le_refl ‖S.W N i‖))
        (add_nonneg (norm_nonneg _) w) (by linarith only [S.positive_d j hj] : 0 ≤ 2*S.d j)]
  apply le_of_mul_le_mul_left _ (d.alt hi)
  linarith only [mul_le_mul_of_nonneg_left h p.pc.le,
    mul_le_mul_of_nonneg_right p.low (mul_nonneg w (S.positive_d j hj).le),
    mul_le_mul_of_nonneg_right (a₀ i hi) (S.positive_d j hj).le,
    congrArg (fun t => t*S.d j) (wsize (d.alt hi))]

theorem low_return (hi : i ∈ S.M) (hx : x ∈ i) (hj : j ∈ S.M) (gx : x ∈ j)
    (hy : y ∈ i) (near : ‖S.Q i y‖ ≤ ε*S.d j) (gap : K*β S N i < β S N j) :
    S.Z N j*(z N (S.Q j x)-z N (S.Q i y)) ≤ η*‖S.W N j‖*S.d j := by
  have e : z N (S.Q j x)-z N (S.Q i y) ≤ η*β S N j*S.d j := by
    have v : 0 < β S N i := div_pos (a₀.pos p.pc hi) (d.alt hi)
    apply le_of_mul_le_mul_left _ p.pc
    linarith only [altitude p d a₀ hi hx hj gx hy near,
      mul_lt_mul_of_pos_right (p.gain gap) (S.positive_d j hj),
      mul_pos v (S.positive_d j hj)]
  linarith only [mul_le_mul_of_nonneg_left e (d.alt hj).le,
    congrArg (fun t => η*t*S.d j) (wsize (d.alt hj))]

end
end Voronoi.Anchors
