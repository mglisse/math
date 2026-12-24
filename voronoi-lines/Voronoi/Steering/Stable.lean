import Voronoi.Steering.Levels

/-!
# Stable readings and the scale of a test angle
-/

namespace Voronoi.Steering

open Exponent Watch Propagation
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}

def slope (X : Sphere u) (v : Site R3) (α : ℝ) := rate X v / (2*α)

structure Stable (X : Sphere u) (v : Site R3) (α : ℝ) : Prop where
  positive : 0 < rate X v
  small : 10^16 * rate X v ≤ α
  fixed : 100 * gap u v * α ≤ rate X v

namespace Stable
variable (s : Stable X v α)
include s

theorem pos : 0 < α := by linarith only [s.small,s.positive]

theorem ps : 0 < slope X v α := div_pos s.positive (by have := s.pos; positivity)

theorem identity : slope X v α * (2*α) = rate X v :=
  div_mul_cancel₀ _ (by have := s.pos; positivity)

theorem scale (tie : X.Tied v) (width : ‖perp v X.q‖ ≤ G) :
    Scale X v G (slope X v α) := by
  refine ⟨tie,?_,width,s.ps,?_,?_⟩
  · rw [← rate_mul]
    exact mul_pos X.pos s.positive
  · apply le_of_mul_le_mul_right _ (mul_pos (by norm_num : (0:ℝ) < 2) s.pos)
    rw [s.identity]
    linarith only [s.fixed,s.positive]
  apply le_of_mul_le_mul_right _ (mul_pos (by norm_num : (0:ℝ) < 2) s.pos)
  rw [mul_assoc,s.identity]
  linarith only [s.small,s.positive]

theorem value_eq (q : turn X A ≤ 2*α) :
    value X A v (slope X v α) = rate X v := by
  apply max_eq_left
  exact (mul_le_mul_of_nonneg_left q s.ps.le).trans_eq
    s.identity

theorem directed (q : turn X A ≤ 2*α) (z : |ε| = 1)
    (p : rate X v ≤ 2*(ε*read X.n v)) :
    Directed X A v (slope X v α) ε := by
  apply quiet z p
  · linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ gap u v from norm_nonneg _),
      s.fixed,s.positive]
  linarith only [mul_le_mul_of_nonneg_left q s.ps.le,s.identity,s.positive]

theorem reach_le (A : Sphere u) :
    A.r * (2*α) ≤ reach X A v (slope X v α) := by
  have h := horizon X A v s.ps
  rw [div_eq_iff s.ps.ne' |>.mpr ((mul_comm _ _).trans s.identity).symm] at h
  exact h

end Stable

end
end Voronoi.Steering
