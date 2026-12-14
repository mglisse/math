import Voronoi.AngularScale.Outside

/-!
# A large edge cannot cover a gap to the right in the current order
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

theorem separation (ab : F a b) (cb : F c b) (cd : F c d)
    (ac : statistic f L θ a < statistic f L θ c)
    (bd : statistic f L θ b < statistic f L θ d) :
    10000*w c d < ‖(L b).p‖ :=
  (mul_le_mul_of_nonneg_right s.basic.large (s.mass cd).le).trans_lt (s.gap ab cb cd ac bd)

theorem inside (ab : F a b) (cb : F c b) (cd : F c d) (hl : F h l)
    (ac : statistic f L θ a < statistic f L θ c)
    (bd : statistic f L θ b < statistic f L θ d)
    (ch : statistic f L θ c < statistic f L θ h)
    (hd : statistic f L θ h < statistic f L θ d)
    (low : ‖(L h).p‖ ≤ 10000*w c d) (high : 10000*w c b ≤ w h l) : False := by
  have g := s.basic
  have p := mul_pos (mul_pos g.pos (s.center cd).pos) s.pos
  have v : ‖(L h).p‖ ≤ η*H c d*θ := by
    refine le_trans ?_ (g.allowed s.pos (s.center cd).pos)
    exact low.trans (mul_le_mul g.large (s.size_weight cd) (s.mass cd).le
      ((by norm_num : (0:ℝ) ≤ 10000).trans g.large))
  have a := s.middle cd hl (.inl rfl) ch hd v
  have b' := mul_le_mul_of_nonneg_left a (mul_pos g.pos s.pos).le
  have gap := s.large g ab cb cd ac bd (s.heights cb)
  unfold jump at gap
  linarith only [s.size_weight hl,s.later cb,high,b',gap,s.mass cb,
    mul_pos (zero_lt_one.trans_le g.big) p]

theorem exclude (ab : F a b) (cb : F c b) (cd : F c d) (hl : F h l)
    (ac : statistic f L θ a < statistic f L θ c)
    (bd : statistic f L θ b < statistic f L θ d)
    (ch : statistic f L θ c < statistic f L θ h)
    (low : ‖(L h).p‖ ≤ 10000*w c d) (high : 10000*w c b ≤ w h l) : False := by
  rcases lt_or_ge (statistic f L θ b) (statistic f L θ h) with t|t
  · have g := s.separation ab cb cd ac bd
    exact s.outside cb hl t (s.offset_pos cb cd bd g) (low.trans g.le) high
  · exact s.inside ab cb cd hl ac bd ch (t.trans_lt bd) low high

end Moment

end
end Voronoi.AngularScale
