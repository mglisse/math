import Voronoi.Steering.Levels

/-!
# The end of the scalar order with small readings
-/

namespace Voronoi.Steering

open Exponent Watch Propagation
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}


theorem narrow (x : Cap f X) (a : Cap f A)
    (s : 4 * gap u v ≤ 1) (z : |ε| = 1) (p : 0 ≤ ε * coord f (v.u-u.u))
    (y : |γ| = 1) (h : 0 ≤ γ*(coord f A.n - coord f X.n))
    (big : 8 * rate X v ≤ gap u v * turn X A) :
    Directed X A v (gap u v) (γ*ε) := by
  have n : 0 ≤ gap u v := norm_nonneg _
  have l : 4 * rate X v ≤ gap u v := by
    linarith only [mul_le_mul_of_nonneg_left (small_arc x a) n,big,n]
  exact dominant x a y h (tangent x s l z p) big

theorem delayed (x : Cap f X) (a : Cap f A)
    (w : Window f X.n t b) (y : Window f A.n h B)
    (l : t + 2*10^6*b ≤ h) (m : 0 ≤ b) (q : 0 ≤ B)
    (s : 4 * gap u v ≤ 1) (z : |ε| = 1) (p : 0 ≤ ε * coord f (v.u-u.u))
    (g : 0 < gap u v) (small : rate X v ≤ gap u v * b) :
    Directed X A v (gap u v) ε ∧ A.r * B ≤ reach X A v (gap u v) := by
  obtain ⟨le,k⟩ := later w y l m q
  have n : 0 ≤ gap u v := norm_nonneg _
  have big : 8 * rate X v ≤ gap u v * turn X A := by
    apply (mul_le_mul_of_nonneg_left small (show (0:ℝ) ≤ 8 by norm_num)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [k,m,q]) n
  have d := narrow x a s z p (show |(1:ℝ)| = 1 by norm_num)
    (by rw [one_mul]; exact sub_nonneg.mpr le) big
  rw [one_mul] at d
  refine ⟨d,(mul_le_mul_of_nonneg_left (by linarith only [k,m] : B ≤ turn X A) A.pos.le).trans ?_⟩
  exact travel X A v g

end
end Voronoi.Steering
