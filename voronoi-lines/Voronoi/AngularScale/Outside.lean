import Voronoi.AngularScale.Compared

/-!
# An edge too large for the gap cannot start beyond its right endpoint
-/

namespace Voronoi.AngularScale

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularCount
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t : ℝ} {H X w : α → α → ℝ} {T : Fin m → ℝ}
variable {o W : ℝ} {ω : Fin m → ℝ}

namespace Moment
variable (s : Moment F f L ε K θ H X w o)
include s

theorem po : 0 < o := zero_lt_one.trans_le s.one

theorem offset_pos (e : F c b) (cd : F c d) (bd : statistic f L θ b < statistic f L θ d)
    (gap : 10000*w c d < ‖(L b).p‖) : 0 < P f L θ c b := by
  by_contra! p
  have far : ‖(L d).p‖ ≤ ‖(L b).p‖ := by linarith only [s.later cd,gap,s.mass cd]
  have z := s.loses e (snd cd) bd far
  have t := (s.tilt (fst cd) (snd cd) (s.orient cd) (s.center e).width).1
  have u := s.positive cd
  have lower := mul_le_mul t (s.positive_avg e p) (div_nonneg (s.scaled e).le (by norm_num))
    ((half_pos u).trans_le t).le
  have small : 10000*w c d < w c b := gap.trans (s.later e)
  have f := mul_lt_mul_of_pos_right small (mul_pos s.po u)
  have a := (abs_le.mp (s.upper cd)).1
  linarith only [z,lower,f,a,mul_pos (s.scaled e) u]

theorem outside (e : F c b) (hl : F h l) (bh : statistic f L θ b < statistic f L θ h)
    (p : 0 < P f L θ c b) (low : ‖(L h).p‖ ≤ ‖(L b).p‖)
    (high : 10000*w c b ≤ w h l) : False := by
  have ch := (s.orient e).trans bh
  have size : ‖(L b).p‖ ≤ ε*H h l*θ := by
    linarith only [s.later e,high,s.size_weight hl,s.mass e]
  have a := s.loses e (fst hl) bh low
  have b' := s.wins e hl bh low size
  have d := (s.denom e bh).1
  have x := s.tilt (fst e) (fst hl) ch (s.center e).width
  have y := s.tilt (fst e) (fst hl) ch (s.center hl).width
  have lx := mul_le_mul_of_nonneg_left (s.negative e p).1 ((half_pos d).trans_le x.1).le
  have uy := mul_le_mul_of_nonneg_left (s.negative hl (s.sign e hl p)).2
    ((half_pos d).trans_le y.1).le
  have cmp : 10000*w c b*o ≤ w h l*o := mul_le_mul_of_nonneg_right high s.po.le
  linarith only [a,b',lx,uy,mul_le_mul_of_nonneg_right x.2 (s.scaled e).le,
    mul_le_mul_of_nonneg_right y.1 (s.scaled hl).le,
    mul_le_mul_of_nonneg_right cmp d.le,mul_pos (s.scaled e) d]

end Moment

end
end Voronoi.AngularScale
