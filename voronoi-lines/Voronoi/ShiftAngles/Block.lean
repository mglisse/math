import Voronoi.AngularScale.Large

/-!
# Three edges with the two middle offsets comparable
-/

namespace Voronoi.ShiftAngles

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale
open scoped Classical
noncomputable section


variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b c d : α} {F : α → α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ : ℝ} {H X : α → α → ℝ}

/-- The restriction on ε allows a constant factor in either direction. -/
theorem slack (g : Scale ε K) : 4*ε ≤ η := by
  linarith only [mul_le_mul_of_nonneg_right g.large g.pos.le,g.pos,g.small]

theorem block (s : Scene F f L ε K θ H X) (g : Scale ε K)
    (ab : F a b) (cb : F c b) (cd : F c d)
    (ac : statistic f L θ a < statistic f L θ c)
    (bd : statistic f L θ b < statistic f L θ d)
    (low : ‖(L c).p‖ ≤ 4*‖(L b).p‖) (high : ‖(L b).p‖ ≤ 4*‖(L c).p‖) :
    False := by
  have cmp (i j : α) (ij : F i j) :
      4*(ε*H i j*θ) ≤ η*H i j*θ := by
    linarith only [mul_le_mul_of_nonneg_right (slack g) (mul_pos (s.center ij).pos s.pos).le]
  have ct := s.orient cb
  refine s.apart ab cd ac ct bd (s.middle ab cd (.inl rfl) ac ct ?_)
    (s.middle cd ab (.inr rfl) ct bd ?_)
  · linarith only [cmp a b ab,(s.center ab).off₂,low]
  linarith only [cmp c d cd,(s.center cd).off₁,high]

end
end Voronoi.ShiftAngles
