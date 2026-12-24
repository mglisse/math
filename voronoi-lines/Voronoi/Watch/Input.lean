import Voronoi.Watch.Test

/-!
# A common scale for small, increasing and stable readings
-/

namespace Voronoi.Watch

open Exponent Exponent.Count Nearest ContactOrder
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T U P : R3}
variable {r s b B G D d h R L K σ ξ α ε δ γ η ρ : ℝ}

/-- B bounds an error in the station. L is the angular scale used
in controlling the quadratic error, and D a reference reading. -/
structure Input (X₀ : Sphere u) (v : Site R3) (B L D : ℝ) : Prop where
  tie : X₀.Tied v
  length : 0 < B
  angle : 0 < L
  dist : 0 < D
  short : X₀.len v ≤ B
  rate : X₀.len v ≤ 4*X₀.r*D
  gap : 10^16 * ‖u.u-v.u‖ ≤ 1
  width : 10^16 * ‖perp v X₀.q‖ ≤ B
  slope : ‖u.u-v.u‖ * L ≤ 10*D
  ratio : ‖perp v X₀.q‖ * L ≤ 10 * B * D

structure Turn (X₀ A : Sphere u) (v : Site R3) (L D ε : ℝ) : Prop where
  safe : A.Safe v
  sign : |ε| = 1
  lower : D ≤ 8 * (ε*read A.n v)
  step : ‖A.n-X₀.n‖ ≤ L

variable {X₀ A : Sphere u}

theorem Turn.pos (t : Turn X₀ A v L D ε) (p : 0 < D) :
    ε*read A.n v = |read A.n v| := by
  have g : 0 < ε*read A.n v := by linarith only [t.lower,p]
  have z := abs_of_pos g
  rw [abs_mul,t.sign,one_mul] at z
  exact z.symm

theorem Turn.large (t : Turn X₀ A v L D ε) (p : 0 < D) :
    D ≤ 8 * |read A.n v| := by rw [← t.pos p]; exact t.lower

namespace Input
variable (c : Input X₀ v B L D) (t : Turn X₀ A v L D ε)
include c t

theorem control : Control A v X₀.q B L ε := by
  have k := t.large c.dist
  have z : 0 < |read A.n v| := by linarith only [k,c.dist]
  refine ⟨X₀.onLine,t.safe,c.length,c.angle,t.sign,z,?_,c.gap,c.width,?_,?_⟩
  · have a : ε^2 = 1 := by rw [← sq_abs,t.sign,one_pow]
    rw [← t.pos c.dist,← mul_assoc,← sq,a,one_mul]
  · linarith only [c.slope,k,c.dist]
  · linarith only [c.ratio,mul_le_mul_of_nonneg_left k c.length.le,mul_pos c.length z]

theorem rate_le : X₀.len v ≤ 100 * X₀.r * |read A.n v| := by
  linarith only [c.rate,mul_le_mul_of_nonneg_left (t.large c.dist) X₀.pos.le,
    mul_pos X₀.pos c.dist]

end Input

end
end Voronoi.Watch
