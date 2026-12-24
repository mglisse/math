import Voronoi.Axial.Capture

/-!
# Measuring a viewing angle from a point close to all tested lines
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

open Set
variable {f g : Frame R3} {i j k l a b c d : Site R3}
variable {O P Q u v w p q z X Y Z V : R3}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n : ℕ} {l₀ z₀ : Fin n → ℝ}
variable {W : Finset (Site R3)}

/-- The angular scale t is measured from the reference vector N.
Q may be any nearby point, for instance one of the winning feet. -/
structure Ray (f : Frame R3) (X Q : R3) (r t : ℝ) : Prop where
  pr : 0 < r
  pt : 0 < t
  small : t ≤ 1/100
  cone : ‖X-Q-r • f.N‖ ≤ 2*r*t
  side : r*t/4 ≤ inner ℝ (X-Q) f.T

namespace Ray
variable (Y₀ : Ray f X Q r t) (G : Tilt f g θ δ)
include Y₀

theorem along (unit : ‖u‖ = 1) : |inner ℝ (X-Q-r • f.N) u| ≤ 2*r*t := by
  have a := abs_real_inner_le_norm (X-Q-r • f.N) u
  rw [unit,mul_one] at a
  exact a.trans Y₀.cone

include G

theorem north (where₀ : θ ≤ t) (unit : ‖u‖ = 1) :
    |inner ℝ (X-Q) u - r * inner ℝ g.N u| ≤ 3*r*t := by
  have a := Y₀.along unit
  rw [inner_sub_left,real_inner_smul_left] at a
  have b := abs_real_inner_le_norm (g.N-f.N) u
  rw [inner_sub_left,unit,mul_one] at b
  have small : 2*δ ≤ 1 := by have := G.tiny; unfold tol at this; linarith only [this]
  have z : |inner ℝ g.N u - inner ℝ f.N u| ≤ t := by
    linarith only [b,G.north,where₀,mul_le_mul_of_nonneg_right small G.pos.le]
  have v := mul_le_mul_of_nonneg_left (abs_le.mp z).1 Y₀.pr.le
  have w := mul_le_mul_of_nonneg_left (abs_le.mp z).2 Y₀.pr.le
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp a).1,w],by linarith only [(abs_le.mp a).2,v]⟩

theorem right (where₀ : θ ≤ t) : r*t/5 ≤ inner ℝ (X-Q) g.T := by
  have a := (abs_real_inner_le_norm (X-Q-r • f.N) (g.T-f.T)).trans
    (mul_le_mul Y₀.cone G.east (norm_nonneg _)
      (by have := Y₀.pr; have := Y₀.pt; positivity))
  rw [inner_sub_left,inner_sub_right,real_inner_smul_left,inner_sub_right,f.NT,sub_zero] at a
  have b := abs_real_inner_le_norm (g.N-f.N) g.T
  rw [inner_sub_left,g.NT,zero_sub,abs_neg,g.normT,mul_one] at b
  have p := mul_pos Y₀.pr Y₀.pt
  have d := mul_le_mul_of_nonneg_right G.tiny p.le
  have w := mul_le_mul_of_nonneg_left ((abs_le.mp (b.trans G.north)).1) Y₀.pr.le
  have z := mul_le_mul_of_nonneg_left where₀ (mul_pos Y₀.pr G.pd).le
  unfold tol at d
  linarith only [Y₀.side,(abs_le.mp a).1,p,d,w,z]

end Ray

end
end Voronoi.Axial
