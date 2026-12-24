import Voronoi.ShortPairs.Lengths

/-!
# The sign change at a separated return
-/

namespace Voronoi.ShortPairs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths

theorem own_sign (e : S.Hit i x y) :
    2*inner ℝ (side S i x y) (normal S i x) = length S i x y * rate S i x y := by
  apply mul_left_cancel₀ (S.positive_r _ e.mem).ne'
  rw [real_inner_comm,side,Stations.residual_dot S i x i,← mul_assoc,
    mul_comm (S.r i) 2,Breadth.chord e.mem e.left e.right,mul_left_comm,
    rate_mul e,length,sq]

theorem other_sign (g : S.Hit j x y)
    (t : 20*‖S.Q i y-S.Q j x‖ ≤ length S j x y) :
    4*inner ℝ (side S i x y) (normal S j x) ≤ -(length S j x y * rate S j x y) ∧
    -(4*length S j x y * rate S j x y) ≤ 2*inner ℝ (side S i x y) (normal S j x) := by
  have pos := length_pos g
  have e : 2*S.r j*inner ℝ (side S i x y) (normal S j x) =
      ‖S.Q i y-S.Q j x‖^2-‖S.Q i y-S.Q j y‖^2 := by
    rw [real_inner_comm,side,Stations.residual_dot S j x j]
    exact Aspect.loss g.mem g.left g.right (S.X i)
  have l : 9/10*length S j x y ≤ ‖S.Q i y-S.Q j y‖ := by
    have d : length S j x y ≤ ‖S.Q i y-S.Q j x‖ + ‖S.Q i y-S.Q j y‖ := by
      unfold length
      linarith only [norm_sub_le_norm_sub_add_norm_sub (S.Q j y) (S.Q i y) (S.Q j x),
        norm_sub_rev (S.Q i y) (S.Q j y)]
    linarith only [d,t,pos]
  have z := pos
  have r : 2*‖S.Q i y-S.Q j x‖ ≤ length S j x y := by linarith only [t,z]
  have k := congrArg (fun u => length S j x y*u) (rate_mul g)
  dsimp only at k
  constructor
  · apply le_of_mul_le_mul_left _ (S.positive_r _ g.mem)
    linarith only [e,k,pow_le_pow_left₀ (by positivity) l 2,
      pow_le_pow_left₀ (by positivity) r 2,sq_nonneg (length S j x y)]
  apply le_of_mul_le_mul_left _ (S.positive_r _ g.mem)
  have v : ‖S.Q i y-S.Q j y‖ ≤ 2*length S j x y := by
    have d := norm_sub_le_norm_sub_add_norm_sub (S.Q i y) (S.Q j x) (S.Q j y)
    rw [norm_sub_rev (S.Q j x) (S.Q j y),← length] at d
    linarith only [d,t,pos]
  linarith only [e,k,pow_le_pow_left₀ (norm_nonneg _) v 2,
    sq_nonneg ‖S.Q i y-S.Q j x‖]

/-- Returning with the earlier moving foot close to the later fixed
foot forces a change of sign. No width or slope assumptions enter. -/
theorem return_turn (e : S.Hit i x y) (g : S.Hit j x y)
    (t : 20*‖S.Q i y-S.Q j x‖ ≤ length S j x y) :
    length S j x y * rate S j x y ≤ 4*‖side S i x y‖*angle S i j x := by
  have b := real_inner_le_norm (side S i x y) (normal S i x - normal S j x)
  rw [inner_sub_right] at b
  unfold angle
  linarith only [b,own_sign e,(other_sign g t).1,mul_pos (length_pos e) (rate_pos e)]

end
end Voronoi.ShortPairs
