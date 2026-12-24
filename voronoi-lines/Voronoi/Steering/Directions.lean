import Voronoi.Steering.Faces

/-!
# Directions and offsets in the normal plane
-/

namespace Voronoi.Steering

open Exponent Watch Propagation
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}

theorem span (x : Cap f X) (p : 4*|inner ℝ X.n P| ≤ ‖P‖)
    (q : 8*|inner ℝ u.u P| ≤ ‖P‖) :
    5*‖P‖ ≤ 9 * |coord f P| := by
  have t := Stations.change x.2 P
  have n := Stations.change x.1 P
  rw [real_inner_comm X.n P] at t
  rw [real_inner_comm u.u P] at n
  unfold coord
  linarith only [t,n,p,q,f.norm_bound P,norm_nonneg P]

theorem points (x : Cap f X) (p : 4*|inner ℝ X.n P| ≤ ‖P‖)
    (q : 8*|inner ℝ u.u P| ≤ ‖P‖)
    (a : |ε| = 1) (t : 0 ≤ ε * coord f P) : Faces f P ε := by
  have w := abs_of_nonneg t
  rw [abs_mul,a,one_mul] at w
  exact ⟨a,by linarith only [span x p q,w,norm_nonneg P]⟩

theorem axis (u v : Site R3) :
    2*inner ℝ u.u (v.u-u.u) = -(gap u v)^2 := by
  rw [gap,norm_sub_sq_real,u.unit,v.unit,inner_sub_right,u.direction_sq]
  ring

theorem tangent (x : Cap f X) (small : 4 * gap u v ≤ 1)
    (low : 4 * rate X v ≤ gap u v)
    (a : |ε| = 1) (t : 0 ≤ ε * coord f (v.u-u.u)) :
    Faces f (v.u-u.u) ε := by
  refine points x ?_ ?_ a t
  · rw [norm_sub_rev,inner_sub_right,real_inner_comm u.u X.n,X.orth,sub_zero]
    change 4*|read X.n v| ≤ gap u v
    linarith only [abs_le_rate X v,low]
  rw [norm_sub_rev]
  change 8*|inner ℝ u.u (v.u-u.u)| ≤ gap u v
  have b : 0 ≤ gap u v := norm_nonneg _
  rw [show 8*|inner ℝ u.u (v.u-u.u)| = 4*|2*inner ℝ u.u (v.u-u.u)| by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring,axis,abs_neg,
    abs_of_nonneg (sq_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_right small b]

end
end Voronoi.Steering
