import Voronoi.TransverseCap.Ratio

/-!
# A large turn is almost perpendicular to every old winning line
-/

namespace Voronoi.TransverseCap

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Transverse Nearby Breadth
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O P Q U V X Y Z : R3} {a b c d t r s ε η δ θ J H A B C D E K M R : ℝ}
variable {n m q : ℕ} {F : Finset (Finset S.label)} {w : Finset S.label → ℝ}

theorem contact (m : i ∈ S.M) (mx : x ∈ i) (n : j ∈ S.M) (my : y ∈ j)
    (pc : 0 < c) (tiny : c ≤ 1/2) (low : 200 ≤ c*c*C) (left : R ≤ S.r i) (right : R ≤ S.r j)
    (large : C*(S.d i+‖S.Q j y-S.Q i x‖) < R*‖normal S i x-normal S j y‖) (mu : u ∈ i) :
    |inner ℝ (S.L u).u (normal S i x)| ≤ c*‖normal S i x-normal S j y‖ ∧
    |inner ℝ (S.L u).u (normal S j y)| ≤ 2*c*‖normal S i x-normal S j y‖ := by
  let d := S.d i+‖S.Q j y-S.Q i x‖
  have dp : 0 < d := add_pos_of_pos_of_nonneg (S.positive_d _ m) (norm_nonneg _)
  have size : ‖S.Q i u-S.Q i x‖ ≤ S.d i := by
    rw [← dist_eq_norm]; exact (S.s.mark _ m).spread _ mu _ mx
  have near : S.r i*‖normal S i x-normal S i u‖ ≤ d := by
    rw [same_station m]
    exact size.trans (le_add_of_nonneg_right (norm_nonneg _))
  have start := norm_sub_le_norm_sub_add_norm_sub (normal S i x) (normal S i u) (normal S j y)
  have last := norm_sub_le_norm_sub_add_norm_sub (normal S i u) (normal S i x) (normal S j y)
  rw [norm_sub_rev (normal S i u) (normal S i x)] at last
  obtain ⟨small,upper,b,l⟩ := ratio (norm_nonneg _) dp (S.positive_r _ m) (S.positive_r _ n)
    pc tiny low left right near start last large
  have z : ‖S.Q j y-S.Q i u‖ ≤ d := by
    unfold d
    linarith only [norm_sub_le_norm_sub_add_norm_sub (S.Q j y) (S.Q i x) (S.Q i u),size,
      norm_sub_rev (S.Q i x) (S.Q i u)]
  constructor
  · have v := abs_real_inner_le_norm (S.L u).u (normal S i x-normal S i u)
    rw [inner_sub_right,normal_orth,sub_zero,(S.L u).unit,one_mul] at v
    exact v.trans small
  have t := along m mu n my pc (by linarith only [tiny]) (z.trans b)
    (by linarith only [l,z])
  rw [inner_sub_right,normal_orth,zero_sub,abs_neg] at t
  linarith only [t,mul_le_mul_of_nonneg_left upper pc.le]

end
end Voronoi.TransverseCap
