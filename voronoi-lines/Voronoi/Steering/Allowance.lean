import Voronoi.Steering.Reference

/-!
# Scaling the shifted station test
-/

namespace Voronoi.Steering

open Exponent Watch Propagation
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}

namespace Scale
variable (s : Scale X v G K)
include s

theorem large (A : Sphere u) : 0 < value X A v K := s.p.trans_le (le_max_left ..)

theorem input {D : ℝ} (l : rate X v ≤ D) :
    Input X v (length X v G K) (D/K) D := by
  have p := s.p.trans_le l
  have d := div_pos p s.positive
  refine ⟨s.tie,s.pos,d,p,s.bigger,?_,?_,?_,?_,?_⟩
  · have g := mul_le_mul_of_nonneg_left l X.pos.le
    rw [rate_mul] at g
    linarith only [g,s.chord]
  · exact (mul_le_mul_of_nonneg_left s.covers (by norm_num)).trans s.small
  · exact (mul_le_mul_of_nonneg_left s.width (by norm_num)).trans s.tiny
  · have z := mul_le_mul_of_nonneg_right s.covers d.le
    rw [mul_div_cancel₀ _ s.positive.ne'] at z
    unfold gap at z
    linarith only [z,p]
  have z := mul_le_mul_of_nonneg_right (s.width.trans s.room) d.le
  rw [mul_assoc (length X v G K),mul_div_cancel₀ _ s.positive.ne'] at z
  linarith only [z,mul_pos s.pos p]

theorem upper (A : Sphere u) : |read A.n v| ≤ 2 * value X A v K := by
  have z := (abs_sub_abs_le_abs_sub _ _).trans (delta X A v)
  have w := mul_le_mul_of_nonneg_left s.covers (show 0 ≤ turn X A from norm_nonneg _)
  have t : rate X v ≤ value X A v K := le_max_left ..
  have r : K * turn X A ≤ value X A v K := le_max_right ..
  linarith only [z,w,t,r,abs_le_rate X v]

end Scale

end
end Voronoi.Steering
