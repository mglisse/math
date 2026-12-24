import Voronoi.Soft.Repeated

/-!
# Retaining the squared long chord at both observations
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}

theorem loss (e : S.Hit j x y) (i : Finset S.label)
    (tiny : ‖S.Q i x-S.Q j x‖ ≤ ShortPairs.length S i x y) :
    4*S.r j*inner ℝ (normal S j x) (side S i x y) + ShortPairs.length S j x y^2 ≤
      16*ShortPairs.length S i x y^2 := by
  let T := S.Q i y
  have f : ‖T-S.Q j x‖ ≤ 2*ShortPairs.length S i x y := by
    change ‖T-S.Q j x‖ ≤ 2*‖T-S.Q i x‖
    change ‖S.Q i x-S.Q j x‖ ≤ ‖T-S.Q i x‖ at tiny
    linarith only [tiny,norm_sub_le_norm_sub_add_norm_sub T (S.Q i x) (S.Q j x)]
  have l : 2*S.r j*inner ℝ (normal S j x) (side S i x y) =
      ‖T-S.Q j x‖^2-‖T-S.Q j y‖^2 := by
    unfold side
    rw [Stations.residual_dot S j x j]
    exact Aspect.loss e.mem e.left e.right (S.X i)
  have w : ShortPairs.length S j x y ≤ ‖T-S.Q j x‖+‖T-S.Q j y‖ := by
    rw [add_comm,norm_sub_rev T (S.Q j y)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have g := pow_le_pow_left₀ (length_pos e).le w 2
  linarith only [l,g,pow_le_pow_left₀ (norm_nonneg _) f 2,
    sq_nonneg (‖T-S.Q j x‖-‖T-S.Q j y‖)]

namespace Meet
variable (p : Meet S a K s i j x u v)
include p

theorem lower (e : S.Hit i x y) (d : S.Hit j x y)
    (l : S.d i ≤ 2*ShortPairs.length S i x y) (r : S.d j ≤ 2*ShortPairs.length S j x y)
    (far : 64*S.r i ≤ S.r j) :
    S.r j*S.d i^2+S.r i*S.d j^2 ≤
      16*S.r i*S.r j*‖side S i x y‖*angle S i j x := by
  have f : ‖S.Q i x-S.Q j x‖ ≤ ShortPairs.length S i x y := by
    linarith only [l,p.shift,p.first,p.ps,mul_le_mul_of_nonneg_right p.left.big p.ps.le]
  have first : 2*S.r i*inner ℝ (normal S i x) (side S i x y) = ShortPairs.length S i x y^2 := by
    unfold side
    rw [Stations.residual_dot S i x i]
    exact Breadth.chord e.mem e.left e.right
  have w := real_inner_le_norm (normal S i x-normal S j x) (side S i x y)
  rw [inner_sub_left,← ShortPairs.angle] at w
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.left.pd.le l 2) p.right.pr.le
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.right.pd.le r 2) p.left.pr.le
  linarith only [a,b,mul_le_mul_of_nonneg_left (loss d i f) p.left.pr.le,
    mul_le_mul_of_nonneg_left w (mul_pos p.left.pr p.right.pr).le,
    congrArg (fun z => S.r j*z) first,mul_le_mul_of_nonneg_right far
      (sq_nonneg (ShortPairs.length S i x y)),mul_nonneg p.left.pr.le (sq_nonneg (ShortPairs.length S i x y))]

end Meet

end
end Voronoi.Soft
