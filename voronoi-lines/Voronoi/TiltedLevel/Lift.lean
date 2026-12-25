import Voronoi.TiltedLevel.Chart

/-!
# Moving the center of the slicing sphere down by one unit of scale
-/

namespace Voronoi.TiltedLevel

open Finset Exponent Exponent.Mixed CenterSlice
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H L : ℝ} {D : Site E}

def lift (f : Frame E) (O : E) (L : ℝ) (P : E) := ‖P-O‖^2 + 2*L*up f O P

theorem lift_continuous (f : Frame E) (O : E) (L : ℝ) : Continuous (lift f O L) := by
  unfold lift up
  fun_prop

theorem ball (f : Frame E) (O P : E) (L : ℝ) :
    ‖P-O+L • f.N‖^2 = lift f O L P + L^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,f.normN,Real.norm_eq_abs,
    mul_one,sq_abs,lift,up]
  ring

theorem size (p : 0 < L) (h : lift f O L P ≤ L^2) : |along f O P| < 2*L := by
  have b := abs_real_inner_le_norm (P-O+L • f.N) f.e
  rw [inner_add_left,real_inner_smul_left,f.Ne,mul_zero,add_zero,f.norme,mul_one] at b
  refine b.trans_lt ?_
  nlinarith only [ball f O P L,sq_pos_of_pos p,h,p]

theorem lift_change (e : chart f O P = chart f O Q) :
    lift f O L P-lift f O L Q =
      (up f O P-up f O Q)*(up f O P+up f O Q+2*L) := by
  have b : P-O = Q-O+(up f O P-up f O Q) • f.N := by rw [← same e]; abel
  unfold lift
  rw [b,norm_add_sq_real,real_inner_smul_right,norm_smul,f.normN,Real.norm_eq_abs,
    mul_one,sq_abs]
  unfold up
  ring

theorem up_mix (f : Frame E) (O P Q : E) (t : ℝ) :
    up f O (mix P Q t) = t*up f O P+(1-t)*up f O Q := by
  simp only [up,inner_sub_left,dot_mix]
  ring

theorem mix_bound (p : 0 ≤ t) (q : t ≤ 1) (P Q : E) :
    lift f O L (mix P Q t) ≤ t*lift f O L P+(1-t)*lift f O L Q := by
  have r : mix P Q t-O = t • (P-O)+(1-t) • (Q-O) := by unfold mix; module
  have n := mul_nonneg (mul_nonneg p (sub_nonneg.mpr q)) (sq_nonneg ‖(P-O)-(Q-O)‖)
  rw [norm_sub_sq_real] at n
  unfold lift
  rw [r,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,up_mix,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
  linarith only [n]

end
end Voronoi.TiltedLevel
