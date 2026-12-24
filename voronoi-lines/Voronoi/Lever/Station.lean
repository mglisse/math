import Voronoi.Lever.Solve

/-!
# The perpendicular at a fixed station
-/

namespace Voronoi.Lever

open Exponent Exponent.Count Nearest ContactOrder Watch Bearing
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T P O : R3}
variable {r s b U W B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}
variable {A E F : Sphere u}

theorem reverse (A : Sphere u) (v : Site R3) (z : u.foot Z = Z) :
    ‖perp v Z‖ ≤ ‖perp v A.q‖ + |A.shift Z| * ‖u.u-v.u‖ := by
  have t := A.shift_perp v z
  rw [← sub_eq_iff_eq_add.mpr t]
  apply le_trans (norm_sub_le ..)
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (slope_le ..) (abs_nonneg _))

/-- The gap of the two directions times the station shift is controlled
by the same product estimate as for the losing line. -/
theorem transfer (A : Sphere u) (v : Site R3) (z : u.foot Z = Z)
    (w : 0 ≤ W) (a : 0 < α) (m : 400*|A.shift Z| ≤ A.r*α)
    (u₀ : ‖u.u-v.u‖ ≤ 1) (d : α*‖u.u-v.u‖ ≤ 4*b)
    (g : A.len v ≤ 4*(A.r*b)) (x : A.r*b ≤ 2000*W)
    (t : |A.shift Z| *(A.r*b) ≤ 10^7*W^2) :
    A.len v ≤ 8000*W ∧ ‖perp v Z‖ ≤ 9000*W := by
  have l := shift a m (norm_nonneg _) u₀ d
  have s : |A.shift Z| * ‖u.u-v.u‖ ≤ 1000*W := by
    refine le_of_sq_le_sq ?_ (by positivity)
    linarith only [l,t,sq_nonneg W]
  constructor <;> linarith only [reverse A v z,A.perp_le v,g,x,s]

theorem power (A : Sphere u) (v : Site R3) (z : u.foot Z = Z)
    (w : 0 ≤ W) (a : 0 < α) (m : 400*|A.shift Z| ≤ A.r*α)
    (u₀ : ‖u.u-v.u‖ ≤ 1) (h : |ε| = 1) (x : 0 ≤ ε*read A.n v)
    (d : α*‖u.u-v.u‖ ≤ 4*(ε*read A.n v))
    (q : -(ε*A.shift Z) ≤ A.r*(ε*read A.n v)/100+100*W)
    (k : ‖perp v Z‖ ≤ W) (g : |inner ℝ A.n (perp v Z)| ≤ 20*W*(ε*read A.n v))
    (o : A.Safe v) :
    A.r*(ε*read A.n v) ≤ 2000*W ∧
      |A.shift Z| *(A.r*(ε*read A.n v)) ≤ 10^7*W^2 := by
  obtain ⟨y,y'⟩ := align u v u₀
  exact solve a w A.pos (norm_nonneg _) k y y' h x m (norm_nonneg _) u₀ d q g (A.whole o z)

end
end Voronoi.Lever
