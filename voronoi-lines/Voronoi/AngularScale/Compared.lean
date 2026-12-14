import Voronoi.AngularScale.Sizes

/-!
# Two score comparisons outside an edge, at its own and another witness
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

theorem denom (e : F c b) (by' : statistic f L θ b < statistic f L θ y) :
    0 < D f L θ c y ∧ D f L θ c b ≤ D f L θ c y := by
  have le : D f L θ c b ≤ D f L θ c y := by
    rw [dif,dif]
    exact sub_le_sub by'.le le_rfl
  exact ⟨(s.positive e).trans_le le,le⟩

theorem precision (e : F c b) (by' : statistic f L θ b < statistic f L θ y) :
    3*ε*θ*‖(L b).p‖ ≤ w c b*o*D f L θ c y/1000 := by
  have a : θ*‖(L b).p‖ ≤ 32*(w c b*o)*D f L θ c y := by
    linarith only [s.spread e,s.upper e,mul_le_mul_of_nonneg_left (s.denom e by').2
      (s.scaled e).le]
  have z := mul_le_mul_of_nonneg_right s.basic.tiny (mul_nonneg s.pos.le (norm_nonneg (L b).p))
  unfold η at z
  linarith only [a,z,mul_pos (s.scaled e) (s.denom e by').1]

/-- At the witness for cb, y loses. In its comparison against c
we may replace the station of y with the smaller station of b. -/
theorem loses (e : F c b) (my : live F y) (by' : statistic f L θ b < statistic f L θ y)
    (low : ‖(L y).p‖ ≤ ‖(L b).p‖) :
    P f L θ c y + slope f L θ (X c b) c y * avg f L θ (H c b) (X c b) c b ≤
      w c b*o*D f L θ c y/1000 := by
  have v := s.center e
  have z := (error f v.pos v.width (s.heights e) low v.off₂).trans (s.precision e by')
  have u := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (v.wins my)) v.pos.le
  have a : avg f L θ (H c b) (X c b) c b ≤ avg f L θ (H c b) (X c b) c y :=
    div_le_div_of_nonneg_right
      (add_le_add_left (s.before (snd e) my by' v.pos v.width).le _) (by norm_num)
  have p := (half_pos (s.denom e by').1).trans_le
    (s.tilt (fst e) my ((s.orient e).trans by') v.width).1
  linarith only [(abs_le.mp z).1,u,mul_le_mul_of_nonneg_left a p.le]

/-- At the hl witness, h wins against c. Replacing the station of c
by the larger one of l gives the opposite inequality. -/
theorem wins (e : F c b) (hl : F h l) (bh : statistic f L θ b < statistic f L θ h)
    (low : ‖(L h).p‖ ≤ ‖(L b).p‖) (size : ‖(L b).p‖ ≤ ε*H h l*θ) :
    -(w c b*o*D f L θ c h/1000) ≤
      P f L θ c h + slope f L θ (X h l) c h * avg f L θ (H h l) (X h l) h l := by
  have v := s.center hl
  have z := (error f v.pos v.width (s.heights e) low size).trans (s.precision e bh)
  have u := div_nonneg (sub_nonneg.mpr (v.wins (fst e))) v.pos.le
  have ch := (s.orient e).trans bh
  have a : avg f L θ (H h l) (X h l) c h ≤ avg f L θ (H h l) (X h l) h l := by
    unfold avg
    rw [add_comm]
    exact div_le_div_of_nonneg_right (add_le_add_left
      (s.before (fst e) (snd hl) (ch.trans (s.orient hl)) v.pos v.width).le _) (by norm_num)
  have p := (half_pos (s.denom e bh).1).trans_le (s.tilt (fst e) (fst hl) ch v.width).1
  linarith only [(abs_le.mp z).2,u,mul_le_mul_of_nonneg_left a p.le]

end Moment

end
end Voronoi.AngularScale
