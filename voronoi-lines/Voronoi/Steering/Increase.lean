import Voronoi.Steering.Directions
import Voronoi.Steering.Arrival

/-!
# When a turn increases the reading or dominates it
-/

namespace Voronoi.Steering

open Exponent Watch Propagation
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}

theorem increase (x : Cap f X) (a : Cap f A)
    (z : |γ| = 1) (h : 0 ≤ γ*(coord f A.n - coord f X.n))
    (p : Faces f (v.u-u.u) ε) :
    2 * turn X A * gap u v ≤ 5 * ((γ*ε) * (read A.n v-read X.n v)) := by
  have t := projection x a z h p
  rw [norm_sub_rev v.u,inner_sub_right,inner_sub_left,inner_sub_left,
    real_inner_comm u.u A.n,real_inner_comm u.u X.n,A.orth,X.orth,sub_zero,sub_zero] at t
  exact t

/-- For sufficiently large turns the old reading need not have
the desired sign. This is also the comparison used for small H. -/
theorem dominant (x : Cap f X) (a : Cap f A)
    (z : |γ| = 1) (h : 0 ≤ γ*(coord f A.n - coord f X.n))
    (p : Faces f (v.u-u.u) ε)
    (big : 8 * rate X v ≤ gap u v * turn X A) :
    Directed X A v (gap u v) (γ*ε) := by
  have g : |-(γ*ε)| = 1 := by rw [abs_neg,abs_mul,z,p.1,one_mul]
  have k := (signed_le g (read X.n v)).trans (abs_le_rate X v)
  have l := increase x a z h p
  have n : 0 ≤ rate X v := (abs_nonneg _).trans (abs_le_rate X v)
  unfold Directed value
  exact max_le (by linarith only [l,big,k,n]) (by linarith only [l,big,k,n])

theorem increasing (x : Cap f X) (a : Cap f A) (h : coord f X.n ≤ coord f A.n)
    (p : Faces f (v.u-u.u) ε) (l : rate X v ≤ 2*(ε*read X.n v)) :
    Directed X A v (gap u v) ε := by
  have m := increase x a (show |(1:ℝ)| = 1 by norm_num)
    (by rw [one_mul]; exact sub_nonneg.mpr h) p
  rw [one_mul] at m
  have n : 0 ≤ rate X v := (abs_nonneg _).trans (abs_le_rate X v)
  have r : 0 ≤ turn X A * gap u v := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  unfold Directed value
  exact max_le (by linarith only [l,n,r,m]) (by linarith only [l,n,r,m])

end
end Voronoi.Steering
