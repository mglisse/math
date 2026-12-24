import Voronoi.Soft.Pressure

/-!
# Comparing the radii using the shared long pair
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

namespace Meet
variable (p : Meet S a K s i j x u v)
include p

theorem error_top : S.r i*a i*error S i x u s ≤ K*s := by
  apply le_of_mul_le_mul_right _ p.left.pd
  linarith only [p.small_error]

theorem own_width (b : Measurements S a t) (e : S.Hit i x y) :
    S.r i*‖side S i x y‖*error S i x u s ≤ K*s*S.d i := by
  have v := (b.band _ e.mem).2 _ e.left _ e.right
  have g : 0 ≤ error S i x u s := (abs_nonneg _).trans (p.left.on p.small)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v p.left.pr.le) g).trans p.small_error

theorem next_width (b : Measurements S a t) (e : S.Hit i x y) (f : S.Hit j x y) :
    S.r j*‖side S i x y‖*error S j x v s ≤ K*s*(7*S.d j+12*S.d i) := by
  have g : 0 ≤ error S j x v s := (abs_nonneg _).trans (p.right.on p.later)
  have w : s ≤ S.d i := by
    linarith only [p.first,p.ps,mul_le_mul_of_nonneg_right p.left.big p.ps.le]
  have z : ‖side S i x y‖ ≤ a j*(7*S.d j+12*S.d i) := by
    refine (other_width b f.mem f.left f.right p.shift).trans (mul_le_mul_of_nonneg_left ?_ p.right.pa.le)
    linarith only [w,Aspect.span e.mem e.left e.right]
  have d := p.left.pd
  have l := p.right.pd
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z p.right.pr.le) g,
    mul_le_mul_of_nonneg_right p.symm.error_top (show 0 ≤ 7*S.d j+12*S.d i by positivity)]

/-- A common long pair controls the radius even when the short
partners used to estimate the turn differ. -/
theorem radius_long (b : Measurements S a t) (e : S.Hit i x y) (d : S.Hit j x y)
    (l : S.d i ≤ 2*ShortPairs.length S i x y) (r : S.d j ≤ 2*ShortPairs.length S j x y) :
    S.r j < 64*S.r i := by
  by_contra! h
  have m : S.r i ≤ S.r j := by linarith only [h,p.left.pr]
  have g := mul_le_mul_of_nonneg_right m (mul_pos (mul_pos p.left.pk p.ps) p.left.pd).le
  have w := mul_le_mul_of_nonneg_left p.turn
    (mul_nonneg (mul_pos p.left.pr p.right.pr).le (norm_nonneg (side S i x y)))
  linarith only [g,w,p.lower e d l r h,
    mul_le_mul_of_nonneg_left (p.own_width b e) p.right.pr.le,
    mul_le_mul_of_nonneg_left (p.next_width b e d) p.left.pr.le,
    mul_le_mul_of_nonneg_right p.first (mul_pos p.right.pr p.left.pd).le,
    mul_le_mul_of_nonneg_right p.last (mul_pos p.left.pr p.right.pd).le,
    mul_pos p.right.pr (sq_pos_of_pos p.left.pd),mul_pos p.left.pr (sq_pos_of_pos p.right.pd)]

end Meet

end
end Voronoi.Soft
