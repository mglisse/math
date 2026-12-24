import Voronoi.Opposite.Turn
import Voronoi.ShortPairs.Return
import Voronoi.ShortPairs.Pin

/-!
# Separated returns with a small first transverse width
-/

namespace Voronoi.Opposite

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ShortPairs
variable {D₀ : S.label → Prop}

structure Jump (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) : Prop where
  left : S.Hit i x y
  right : S.Hit j x y
  step : 1000*length S i x y ≤ length S j x y
  drift : 50*‖S.Q i x-S.Q j x‖ ≤ length S j x y
  narrow : Chords.slope S x y ≤ 1
  cap : angle S i j x ≤ 1
  low : 10000*‖side S i x y‖ ≤ Chords.slope S x y*length S j x y

namespace Jump
variable (b : Jump S i j x y)
include b

theorem turn_cost : length S j x y*rate S j x y ≤ 4*‖side S i x y‖*angle S i j x := by
  apply return_turn b.left b.right
  have t : ‖S.Q i y-S.Q j x‖ ≤ length S i x y+‖S.Q i x-S.Q j x‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith only [t,b.drift,b.step,length_pos b.right]

theorem gap : Chords.slope S x y*angle S i j x ≤ 16*(rate S i x y+rate S j x y) :=
  (axes b.left b.right.mem b.right.left b.narrow b.cap).trans
    (mul_le_mul_of_nonneg_left (add_le_add (slope_rate b.left) (slope_rate b.right)) (by norm_num))

theorem rates : rate S j x y ≤ rate S i x y := by
  have d : 0 ≤ angle S i j x := norm_nonneg _
  apply le_of_mul_le_mul_left _ (length_pos b.right)
  linarith only [b.turn_cost,mul_le_mul_of_nonneg_right b.low d,
    mul_le_mul_of_nonneg_left b.gap (length_pos b.right).le,
    mul_pos (length_pos b.right) (rate_pos b.left)]

theorem radii : 1000*S.r i ≤ S.r j := by
  apply le_of_mul_le_mul_right _ (rate_pos b.right)
  linarith only [b.step,rate_mul b.left,rate_mul b.right,
    mul_le_mul_of_nonneg_left b.rates (S.positive_r _ b.left.mem).le]

end Jump

end
end Voronoi.Opposite
