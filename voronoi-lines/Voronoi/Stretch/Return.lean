import Voronoi.ShortPairs.Rate
import Voronoi.Opposite.Turn

/-!
# Recovering the turn from a much longer second chord
-/

namespace Voronoi.Stretch

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}

/-- The gap times the later length is small compared with the
transverse component at the earlier observation. -/
structure Move (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) : Prop where
  start : S.Hit i x y
  finish : S.Hit j x y
  cap : angle S i j x ≤ 1
  order : length S i x y ≤ length S j x y
  near : 20*‖S.Q i y-S.Q j x‖ ≤ length S j x y
  slow : 10^6*Chords.slope S x y*length S j x y ≤ ‖side S i x y‖
  first : 10*‖side S i y x‖ ≤ length S i x y
  last : 10*‖side S j y x‖ ≤ length S j x y

namespace Move
variable (p : Move S i j x y)
include p

theorem positive : 0 < ‖side S i x y‖ :=
  (mul_pos (mul_pos (by norm_num) (slant p.start p.first))
    (length_pos p.finish)).trans_le p.slow

theorem rates : rate S i x y ≤ 4*rate S j x y ∧ rate S j x y ≤ 4*rate S i x y := by
  apply rate_comp p.start p.finish p.first p.last
  rw [norm_sub_rev (S.L x).u,← Chords.slope]
  have v := return_upper p.start p.finish p.cap p.positive p.near
  have g := slant p.start p.first
  apply le_of_mul_le_mul_left _ p.positive
  linarith only [mul_le_mul_of_nonneg_left v g.le,
    mul_le_mul_of_nonneg_right p.slow (rate_pos p.finish).le,
    mul_le_mul_of_nonneg_right p.slow (rate_pos p.start).le,
    mul_le_mul_of_nonneg_left p.order (mul_pos g (rate_pos p.start)).le,
    mul_pos p.positive (rate_pos p.start),mul_pos p.positive (rate_pos p.finish)]

theorem estimate :
    length S j x y^2 ≤ 4*S.r j*angle S i j x*‖side S i x y‖ ∧
    S.r j*angle S i j x*‖side S i x y‖ ≤ 320*length S j x y^2 := by
  have r := S.positive_r _ p.finish.mem
  have u := congrArg (fun w => length S j x y*w) (rate_mul p.finish)
  dsimp only at u
  constructor
  · linarith only [u,mul_le_mul_of_nonneg_left (return_turn p.start p.finish p.near) r.le]
  have g := mul_le_mul p.order p.rates.1 (rate_pos p.start).le (length_pos p.finish).le
  have v := return_upper p.start p.finish p.cap p.positive p.near
  linarith only [u,mul_le_mul_of_nonneg_left g r.le,mul_le_mul_of_nonneg_left v r.le]

end Move

end
end Voronoi.Stretch
