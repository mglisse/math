import Voronoi.ShortPairs.Rate

/-!
# Separated returns force increasing radii and increasing turns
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

structure Leap (S : Sample R3 χ) (a t : Finset S.label → ℝ) (K : ℝ)
    (O : R3) (i j : Finset S.label) (x y : S.label) : Prop where
  p : Setup S a t K
  f : Pin S a K O i x y
  g : Pin S a K O j x y
  narrow : 10*‖side S i y x‖ ≤ length S i x y
  step : 1000000000*K*length S i x y ≤ length S j x y

namespace Leap

variable (b : Leap S a t K O i j x y)
include b

theorem large : 1000000000*length S i x y ≤ length S j x y := by
  linarith only [b.step,mul_le_mul_of_nonneg_right b.p.big b.f.pos.le]

theorem big : 100*length S i x y ≤ length S j x y := by linarith only [b.large,b.f.pos]

theorem next : 10*‖side S j y x‖ ≤ length S j x y := by
  apply b.f.narrow b.g b.p
  linarith only [b.step,mul_pos b.p.pos b.f.pos]

theorem rates : rate S i x y ≤ 4*rate S j x y ∧ rate S j x y ≤ 4*rate S i x y :=
  b.f.rates b.g b.p b.big b.narrow b.next

theorem radii : 1000000*S.r i ≤ S.r j := by
  apply le_of_mul_le_mul_right _ b.g.rate_pos
  linarith only [b.large,mul_le_mul_of_nonneg_left b.rates.2 b.f.pr.le,
    rate_mul b.f.hit,rate_mul b.g.hit,b.f.pos]

theorem high : ‖side S i x y‖*angle S i j x ≤ 128*length S j x y*rate S j x y := by
  linarith only [b.f.turns_high b.g b.p b.big,mul_le_mul_of_nonneg_left b.rates.1 b.f.pos.le,
    mul_le_mul_of_nonneg_right b.big b.g.rate_pos.le,mul_pos b.f.pos b.g.rate_pos]

theorem trans (c : Leap S a t K O j k x y) : Leap S a t K O i k x y :=
  ⟨b.p,b.f,c.g,b.narrow,b.step.trans (by linarith only [c.big,c.f.pos])⟩

theorem turn (c : Leap S a t K O j k x y) : angle S i j x ≤ angle S j k x := by
  have t := mul_le_mul_of_nonneg_right (b.f.sides b.g b.big).2
    (show 0 ≤ angle S j k x from norm_nonneg _)
  apply le_of_mul_le_mul_left _ (b.f.spread b.p)
  linarith only [b.high,t,c.f.turns_low c.g c.big,
    mul_le_mul_of_nonneg_left c.rates.1 c.f.pos.le,
    mul_le_mul_of_nonneg_right c.large c.g.rate_pos.le,mul_pos c.f.pos c.g.rate_pos]

end Leap

end
end Voronoi.ShortPairs
