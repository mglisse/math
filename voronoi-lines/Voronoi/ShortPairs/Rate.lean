import Voronoi.ShortPairs.Signs

/-!
# Twice the transverse width as a threshold for comparing speeds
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

/-- A nearly axial chord determines the slope on its second line. -/
theorem rate_control (e : S.Hit i x y) (a₀ : 10*‖side S i y x‖ ≤ length S i x y) :
    slope S i x y ≤ rate S i x y ∧ rate S i x y ≤ 2*slope S i x y := by
  constructor
  · apply le_of_mul_le_mul_left _ (S.positive_r _ e.mem)
    rw [rate_mul e]
    exact (slope_size e.mem _ _).1
  apply le_of_mul_le_mul_left _ (S.positive_r _ e.mem)
  rw [rate_mul e]
  linarith only [a₀,(slope_size e.mem x y).2,length_pos e]

theorem rate_comp (e : S.Hit i x y) (f : S.Hit j x y)
    (a₀ : 10*‖side S i y x‖ ≤ length S i x y) (a₁ : 10*‖side S j y x‖ ≤ length S j x y)
    (err : 10*‖(S.L x).u-(S.L y).u‖*angle S i j x ≤ rate S i x y+rate S j x y) :
    rate S i x y ≤ 4*rate S j x y ∧ rate S j x y ≤ 4*rate S i x y := by
  have b := gap_slope S j i x y
  rw [angle,norm_sub_rev (normal S j x)] at b
  constructor
  · linarith only [(rate_control e a₀).2,(rate_control f a₁).1,err,
      gap_slope S i j x y,rate_pos f]
  change slope S j x y ≤ slope S i x y + _ * angle S i j x at b
  linarith only [(rate_control f a₁).2,(rate_control e a₀).1,err,b,rate_pos e]

namespace Pin

variable (f : Pin S a K O i x y) (g : Pin S a K O j x y)
variable (p : Setup S a t K)
include f g

omit g in
theorem slope_top : slope S i x y ≤ rate S i x y := by
  apply le_of_mul_le_mul_left _ f.pr
  rw [rate_mul f.hit]
  exact (slope_size f.hit.mem _ _).1

omit g in
theorem slope_bottom (u : 10*‖side S i y x‖ ≤ length S i x y) :
    rate S i x y ≤ 2*slope S i x y :=
  (rate_control f.hit u).2

include p

theorem rate_error (big : 100*length S i x y ≤ length S j x y) :
    10*‖(S.L x).u-(S.L y).u‖*angle S i j x ≤ rate S i x y+rate S j x y := by
  let σ := ‖(S.L x).u-(S.L y).u‖
  have v := f.turns_high g p big
  have q : 100000000*σ*length S j x y ≤ 2*‖side S i x y‖ :=
    (g.slow).trans (f.sides g big).2
  have e : 100000000*σ*length S i x y ≤ 2*‖side S i x y‖ := by
    linarith only [f.slow,f.spread p]
  apply le_of_mul_le_mul_left _ (f.spread p)
  linarith only [mul_le_mul_of_nonneg_left v (norm_nonneg ((S.L x).u-(S.L y).u)),
    mul_le_mul_of_nonneg_right q g.rate_pos.le,mul_le_mul_of_nonneg_right e f.rate_pos.le,
    mul_pos (f.spread p) f.rate_pos,mul_pos (f.spread p) g.rate_pos]

theorem rates (big : 100*length S i x y ≤ length S j x y)
    (a₀ : 10*‖side S i y x‖ ≤ length S i x y) (a₁ : 10*‖side S j y x‖ ≤ length S j x y) :
    rate S i x y ≤ 4*rate S j x y ∧ rate S j x y ≤ 4*rate S i x y :=
  rate_comp f.hit g.hit a₀ a₁ (f.rate_error g p big)

end Pin

end
end Voronoi.ShortPairs
