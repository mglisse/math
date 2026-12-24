import Voronoi.ShortPairs.Turn

/-!
# A lower bound using the transverse width of the actual long chord
-/

namespace Voronoi.ShortPairs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t h w g : Finset S.label → ℝ}
open Breadth Paths

/-- Keeping the residual of one specified long contact lets us use its
line at the second mark even when the full width there is very small. -/
theorem lower (mi : i ∈ S.M) (mj : j ∈ S.M) (mx : x ∈ i) (lx : x ∈ j) (my : y ∈ i)
    (tiny : ‖S.Q i x-S.Q j x‖ ≤ ‖S.Q i y-S.Q i x‖) (far : 64*S.r i ≤ S.r j) :
    ‖S.Q i y-S.Q i x‖^2 ≤
      4*S.r i*‖side S i x y‖*‖normal S i x-normal S j x‖ := by
  let W := (S.L x).residual (S.Q i y)
  have f : ‖S.Q i y-S.Q j x‖ ≤ 2*‖S.Q i y-S.Q i x‖ := by
    linarith only [tiny,norm_sub_le_norm_sub_add_norm_sub (S.Q i y) (S.Q i x) (S.Q j x)]
  have l := Breadth.chord mi mx my
  rw [← Stations.residual_dot] at l
  have r := Breadth.support mj lx i y
  rw [← Stations.residual_dot] at r
  have b : 2*S.r i*inner ℝ (normal S j x) W ≤ ‖S.Q i y-S.Q i x‖^2/16 := by
    rcases le_total 0 (inner ℝ (normal S j x) W) with z₀|z₀
    · linarith only [mul_le_mul_of_nonneg_right far z₀,r,
        pow_le_pow_left₀ (norm_nonneg _) f 2]
    exact (mul_nonpos_of_nonneg_of_nonpos (by have := S.positive_r _ mi; positivity)
      z₀).trans (by positivity)
  have h := real_inner_le_norm (normal S i x-normal S j x) W
  rw [inner_sub_left] at h
  unfold side
  linarith only [l,b,sq_nonneg ‖S.Q i y-S.Q i x‖,
    mul_le_mul_of_nonneg_left h (S.positive_r _ mi).le]

theorem other_width (p : Measurements S a t) (mj : j ∈ S.M) (lx : x ∈ j) (ly : y ∈ j)
    (s₀ : ‖S.Q i x-S.Q j x‖ ≤ s) :
    ‖side S i x y‖ ≤ a j*(7*S.d j+6*‖S.Q i y-S.Q i x‖+6*s) := by
  have z := Returns.shift p mj ly lx (S.Q i y)
  have r : (S.L y).residual (S.Q i y) = 0 := by simp [Sample.Q,Site.residual,Site.foot]
  rw [r,norm_zero,zero_add] at z
  have v : ‖S.Q i y-S.Q j y‖ ≤ ‖S.Q i y-S.Q i x‖+s+S.d j := by
    linarith only [s₀,Aspect.span mj ly lx,
      norm_sub_le_norm_sub_add_norm_sub (S.Q i y) (S.Q i x) (S.Q j x),
      norm_sub_le_norm_sub_add_norm_sub (S.Q i y) (S.Q j x) (S.Q j y)]
  unfold side
  linarith only [z,mul_le_mul_of_nonneg_left v (p.pa _ mj).le]

end
end Voronoi.ShortPairs
