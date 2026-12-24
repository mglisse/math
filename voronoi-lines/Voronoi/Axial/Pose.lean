import Voronoi.Axial.Motion
import Voronoi.Exponent.NormalView

/-!
# Normal matching when stations can be far apart
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z V : E}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

open Set

abbrev tol : ℝ := 1/1000000000000
theorem tol_pos : 0 < tol := by norm_num [tol]

structure Pose (f : Frame E) (c : Site E) (θ ρ t x η : ℝ) : Prop where
  pos : 0 < θ
  size : 4*θ ≤ 1
  time : t ∈ Icc (θ/2) (2*θ)
  pr : 0 < ρ
  ph : 0 < η
  cap : η ≤ tol
  near : ‖c.u-f.e‖ ≤ η
  tilt : |inner ℝ c.u f.N| ≤ tol*θ
  off : ‖c.p‖ ≤ tol*ρ*t
  width : η*|x| ≤ tol*t

namespace Pose
variable (P : Pose f c θ ρ t x η)
include P

theorem pt : 0 < t := by linarith only [P.time.1,P.pos]
theorem ht : t ≤ 1 := by linarith only [P.time.2,P.size,P.pos]

theorem strip : Strip t ρ (ρ*x) η (2*tol) := by
  refine ⟨P.pt,P.ht,P.pr,P.ph,P.cap.trans (by norm_num [tol]),by norm_num [tol],?_⟩
  rw [abs_mul,abs_of_pos P.pr]
  linarith only [mul_le_mul_of_nonneg_left P.width P.pr.le,
    mul_pos (mul_pos tol_pos P.pr) P.pt]

theorem close : Close f t ρ η (2*tol) c :=
  ⟨P.near,P.tilt.trans (by
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [P.time.1]) tol_pos.le),
    by linarith only [P.off,mul_pos (mul_pos tol_pos P.pr) P.pt]⟩

theorem aim : Angular.Aim f c ρ t (ρ • f.V t x) := by
  refine ⟨P.pt,P.ht,P.pr,by simp [real_inner_smul_left],by simp [real_inner_smul_left],?_⟩
  intro w unit perp
  have a := P.close.foot_component P.strip unit perp
  rw [chart] at a
  unfold tol at a
  linarith only [a,mul_pos P.pr P.pt]

theorem axis : inner ℝ c.u f.e ≠ 0 := by
  have b := abs_real_inner_le_norm (c.u-f.e) f.e
  rw [inner_sub_left,f.ee,f.norme,mul_one] at b
  have a := P.near.trans P.cap
  unfold tol at a
  intro z
  linarith only [(abs_le.mp b).1,z,a]

theorem station : η*|c.station (ρ • f.V t x)| ≤ 2*tol*ρ*t := by
  have a := P.close.shift_small P.strip
  rw [shift,chart] at a
  have b := abs_sub (c.station (ρ • f.V t x) - ρ*x) (-(ρ*x))
  rw [sub_neg_eq_add,sub_add_cancel,abs_neg,abs_mul,abs_of_pos P.pr] at b
  have v := mul_le_mul_of_nonneg_left b P.ph.le
  have w := mul_le_mul_of_nonneg_left a P.ph.le
  have g := mul_le_mul_of_nonneg_left P.width P.pr.le
  have d := mul_le_mul_of_nonneg_right P.cap (mul_pos P.pr P.pt).le
  unfold tol at w g d ⊢
  linarith only [v,w,g,d,mul_pos P.pr P.pt]

end Pose

end
end Voronoi.Axial
