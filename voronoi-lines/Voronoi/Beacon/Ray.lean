import Voronoi.Steering.End

/-!
# A transverse observation along a long chord
-/

namespace Voronoi.Beacon

open Exponent Watch Propagation Steering
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}


/-- The chord has length at most d and transverse width comparable to h.
At the first end alone the width might be small. -/
structure Ray (X : Sphere u) (v : Site R3) (d h : ℝ) : Prop where
  tie : X.Tied v
  pd : 0 < d
  ph : 0 < h
  less : h ≤ d
  len : X.len v ≤ d
  width : ‖perp v X.q‖ ≤ h
  thick : h ≤ 20 * (‖perp v X.q‖ + 2*d*gap u v)
  swing : d * gap u v ≤ 10*h
  slim : 100 * gap u v ≤ 1

def Tight (u v : Site R3) (d h : ℝ) := 10^6 * d * gap u v ≤ h

namespace Ray
variable (p : Ray X v d h)
include p

theorem lower (k : Tight u v d h) : h ≤ 25 * ‖perp v X.q‖ := by
  unfold Tight at k
  linarith only [p.thick,k,p.ph]

theorem off : 8 * |inner ℝ u.u (perp v X.q)| ≤ ‖perp v X.q‖ := by
  have t := abs_real_inner_le_norm (u.u-v.u) (perp v X.q)
  rw [inner_sub_left,perp_orth,sub_zero] at t
  have z := p.slim
  unfold gap at z
  linarith only [t,mul_le_mul_of_nonneg_right z (norm_nonneg (perp v X.q)),
    norm_nonneg (perp v X.q)]

end Ray

end
end Voronoi.Beacon
