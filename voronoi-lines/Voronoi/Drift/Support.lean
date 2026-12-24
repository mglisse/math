import Voronoi.Drift.Visit

/-!
# Keeping the square of the earlier chord
-/

namespace Voronoi.Drift

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset S.label} {a t h w g : Finset S.label → ℝ}
open Breadth Paths
variable {μ b₁ : ℝ}

namespace Visit
variable (b : Visit S a t i j x L μ)
include b

theorem advance (v : y ∈ i) :
    inner ℝ (ContactOrder.move S i j x) (S.Q i x-S.Q i y) ≤
      L * fee S a i j x L * S.d i := by
  let W := (S.L x).residual (S.Q i y)
  have w : ‖W‖ ≤ a i*S.d i := (b.data.band _ b.left).2 _ b.before _ v
  have n := (real_inner_le_norm (normal S i x-normal S j x) W).trans
    (mul_le_mul_of_nonneg_left w (norm_nonneg _))
  rw [inner_sub_left,Stations.residual_dot S i x i,Stations.residual_dot S j x i,
    norm_sub_rev (normal S i x)] at n
  have e := (real_inner_le_norm (S.Q j x-S.Q i x) (S.Q i x-S.Q i y)).trans
    (mul_le_mul_of_nonneg_left (Aspect.span b.left v b.before) (norm_nonneg _))
  rw [resolve b.left b.right,inner_add_left,real_inner_smul_left,inner_sub_left (normal S j x)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b.sum (S.positive_d _ b.left).le)
  unfold slide bend
  rw [inner_sub_right (normal S j x),inner_sub_right (normal S i x)]
  rw [inner_sub_right,inner_sub_right (normal S j x)] at n
  linarith only [e,mul_le_mul_of_nonneg_left n b.scale.posR.le]

theorem power_bound (v : y ∈ i) :
    L*μ*‖S.Q i y-S.Q i x‖^2 + (‖S.X j-S.Q i y‖^2-S.r j^2) ≤
      slide S i j x^2 + 2*L*fee S a i j x L*S.d i := by
  have id : 2*inner ℝ (S.X j-S.X i) (S.Q i y-S.Q i x) =
      ‖S.X j-S.Q i x‖^2-‖S.X j-S.Q i y‖^2 := by
    by_cases h : x = y
    · simp [h]
    exact power_gap (show S.Hit i x y from ⟨b.left,b.before,v,h⟩) j
  rw [ContactOrder.travel S i j x,inner_add_left,real_inner_smul_left,power b.right b.after] at id
  have z := b.advance v
  rw [← neg_sub (S.Q i y) (S.Q i x),inner_neg_right] at z
  have m := (div_eq_iff b.scale.pos.ne').mp b.ratio
  rw [m] at id
  unfold slide
  linarith only [id,z,congrArg (L*μ*·) (Breadth.chord b.left b.before v)]


theorem radius :
    μ*S.d i ≤ 9*fee S a i j x L := by
  obtain ⟨z,l,e⟩ := Travel.distant b.left x
  have n := pow_le_pow_left₀ (S.positive_r _ b.right).le (avoids_contact b.right i z) 2
  have f := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (S.positive_d _ b.left).le e 2)
    (mul_nonneg b.scale.posL.le b.diff)
  refine limit b.scale.big b.diff b.low b.nonneg ?_
  have w := b.power_bound l
  have t₀ : slide S i j x ^2 ≤ fee S a i j x L ^2 := pow_le_pow_left₀ (norm_nonneg _) b.side 2
  linarith only [n,f,w,t₀]

theorem other_square (v : y ∈ i) (w : y ∈ j) :
    slide S i j y^2 ≤ fee S a i j x L^2 + 2*L*fee S a i j x L*S.d i := by
  have e := b.power_bound v
  rw [power b.right w,add_sub_cancel_left] at e
  exact (le_add_of_nonneg_left
    (mul_nonneg (mul_nonneg b.scale.posL.le b.diff) (sq_nonneg _))).trans <|
    e.trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) b.side 2) le_rfl)

end Visit

end
end Voronoi.Drift
