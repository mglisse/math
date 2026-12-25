import Voronoi.NearAxes.Choose

/-!
# Cartesian error estimates for a shifted observation
-/

namespace Voronoi.NearAxes

open Finset Exponent Exponent.Count Exponent.Nearest Angular Height ContactOrder ShiftAngles
open scoped Classical
noncomputable section

variable {d n q m b : ℕ} {S : Sample R3 (some d)}
variable {i j k : Finset S.label} {x y u v : S.label}
variable {c t r A C : ℝ} {X V B O : R3} {f : Frame R3} {o : Bool}
variable {p : Polar.Parameters R3 q} {w : S.label → Bool}

structure Ray (f : Frame R3) (c t r : ℝ) (X : R3) : Prop where
  pos : 0 < t
  cap : t ≤ c
  rad : r ∈ Set.Icc (1:ℝ) 2
  close : ‖X - r • f.N - t • f.T‖ ≤ 30*c*t

theorem Ray.project (h₀ : Ray f c t r X) :
    ‖h f.N X - t • f.T‖ ≤ 30*c*t := by
  have n : h f.N f.N = 0 := by
    rw [horizontal,alt,f.NN,one_smul,sub_self]
  have e : h f.N f.T = f.T := by
    rw [horizontal,alt,f.NT,zero_smul,sub_zero]
  have g := (h_bound f.normN _).trans h₀.close
  rwa [map_sub,map_sub,map_smul,map_smul,n,e,smul_zero,sub_zero] at g

theorem Ray.height (h₀ : Ray f c t r X) (g : Fine p c) :
    z f.N X ∈ Set.Icc (1/2:ℝ) 3 := by
  have e := (z_bound f.normN _).trans h₀.close
  rw [alt,inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    f.NN,f.NT,mul_zero,sub_zero,mul_one,← alt] at e
  have w := mul_le_mul_of_nonneg_right g.tiny h₀.pos.le
  constructor <;> linarith only [w,g.tiny,h₀.cap,h₀.rad.1,h₀.rad.2,(abs_le.mp e).1,(abs_le.mp e).2]

theorem Ray.width (h₀ : Ray f c t r X) (g : Fine p c) :
    ‖h f.N X‖ ∈ Set.Icc (t/2) (2*t) := by
  have e := (abs_norm_sub_norm_le _ _).trans h₀.project
  rw [norm_smul,f.normT,mul_one,Real.norm_of_nonneg h₀.pos.le] at e
  constructor <;> linarith only [mul_le_mul_of_nonneg_right g.tiny h₀.pos.le,
    (abs_le.mp e).1,(abs_le.mp e).2,h₀.pos]

theorem Ray.direction (h₀ : Ray f c t r X) (g : Fine p c) :
    ‖Polar.ray f.N X-f.T‖ < p.δ := by
  have l := (h₀.width g).1
  have a : 0 < ‖h f.N X‖ := (half_pos h₀.pos).trans_le l
  apply lt_of_mul_lt_mul_left _ a.le
  have u := NearFoot.normalized f.normT a h₀.pos.le
  unfold Polar.ray
  linarith only [u,h₀.project,mul_le_mul_of_nonneg_right g.mesh h₀.pos.le,
    mul_le_mul_of_nonneg_left l p.pos.le,mul_pos g.pos h₀.pos]

end
end Voronoi.NearAxes
