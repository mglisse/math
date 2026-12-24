import Voronoi.Lever.Interval

/-!
# A regular middle step orders the two far directions
-/

namespace Voronoi.Lever

open Exponent Exponent.Count Nearest ContactOrder Watch Bearing
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T P O : R3}
variable {r s b U W B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}
variable {A E F : Sphere u}

open Arena

variable {f : Frame R3} {B₁ B₂ : ℝ}

theorem close (x : Framed f B₁ u) (y : Framed f B₁ v) : ‖u.u-v.u‖ ≤ 1 := by
  have t := dist_triangle u.u f.e v.u
  rw [dist_comm f.e v.u,dist_eq_norm,dist_eq_norm,dist_eq_norm] at t
  linarith only [t,x.axis,y.axis,Bearing.small]

theorem measured (x : Framed f B₁ u) (y : Framed f B₁ v)
    (t : Aim f B₁ B₂ A.n α) (m : Regular f B₁ B₂ (v.u-u.u)) :
    α*‖u.u-v.u‖ ≤ 4*|read A.n v| := by
  have c := m.large (direction y x) (cone t)
  rw [inner_sub_right,real_inner_comm u.u A.n,A.orth,sub_zero,norm_sub_rev v.u] at c
  exact c

theorem compare (x : Framed f B₁ u) (y : Framed f B₁ v) (z : Framed f B₁ w)
    (t : Aim f B₁ B₂ A.n α) (j : Long A v ε d)
    (m : Regular f B₁ B₂ (v.u-u.u)) (n : Regular f B₁ B₂ (w.u-u.u))
    (p : ε*read A.n v ≤ ε*read A.n w) :
    Compare A v w ε α := by
  have a := measured x y t m
  have b := measured x z t n
  rw [←j.abs] at a
  rw [←eq_abs j.sign (j.positive.le.trans p)] at b
  exact ⟨close x y,close x z,a,b,p⟩

end
end Voronoi.Lever
