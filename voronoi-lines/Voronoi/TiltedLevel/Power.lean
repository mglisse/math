import Voronoi.TiltedLevel.Lift

/-!
# Affine supports for the translated and tilted lift
-/

namespace Voronoi.TiltedLevel

open Finset Exponent Exponent.Mixed CenterSlice
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H L : ℝ} {D : Site E}

def plane (f : Frame E) (O : E) (L : ℝ) (X : E) (a : ℝ) (P : E) :=
  ‖O‖^2 + 2*inner ℝ (X-O) P - 2*a + 2*L*up f O P

theorem error (f : Frame E) (O : E) (L : ℝ) (X : E) (a : ℝ) (P : E) :
    plane f O L X a P-lift f O L P = 2*(inner ℝ X P-‖P‖^2/2-a) := by
  rw [plane,lift,norm_sub_sq_real,inner_sub_left,real_inner_comm O P]
  ring

theorem plane_foot (f : Frame E) (O : E) (L : ℝ) (X : E) (D : Site E) :
    plane f O L X (D.score X) (D.foot X) = lift f O L (D.foot X) := by
  apply sub_eq_zero.mp
  rw [error,D.power,sub_self,mul_zero]

theorem plane_at (f : Frame E) (O : E) (L : ℝ) (X : E) (t : ℝ) (d : D.score X ≤ a) :
    plane f O L X a (D.atStation t) ≤ lift f O L (D.atStation t) := by
  apply sub_nonpos.mp
  rw [error,D.power_at]
  linarith only [d,sq_nonneg (t-D.station X)]

theorem plane_lt (f : Frame E) (O : E) (L : ℝ) (X : E) (d : D.score X < a) (Y : E) :
    plane f O L X a (D.foot Y) < lift f O L (D.foot Y) := by
  apply sub_neg.mp
  rw [error,Site.foot,D.power_at]
  linarith only [d,sq_nonneg (D.station Y-D.station X)]

theorem plane_mix (P Q : E) (t : ℝ) :
    plane f O L X a (mix P Q t) = t*plane f O L X a P+(1-t)*plane f O L X a Q := by
  unfold plane
  rw [up_mix,mix,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem plane_change (e : chart f O P = chart f O Q) :
    plane f O L X a P-plane f O L X a Q =
      2*(up f O P-up f O Q)*(up f O X+L) := by
  unfold plane
  linear_combination 2*inner_same X e

end
end Voronoi.TiltedLevel
