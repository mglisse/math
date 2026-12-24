import Voronoi.Bracket.Inside

/-!
# The reversed offset and the projected reading
-/

namespace Voronoi.Bracket

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Watch Bearing
variable {u v : Site R3} {Z N P X Y U : R3}
variable {s c P₀ r T J W H M δ α β ε ξ σ ρ : ℝ} {a : Sphere u} {b : Sphere v}

theorem foot (v : Site R3) (Z : R3) : v.foot (v.foot Z) = v.foot Z := by
  rw [Site.foot,Site.foot,Site.station_at]

theorem back (h : u.foot Z = Z) (v : Site R3) :
    perp u (v.foot Z) = -slice u (perp v Z) := by
  have t := foot_add u Z (perp v Z) 1
  rw [one_smul,show Z+perp v Z = v.foot Z by rw [perp]; abel,
    one_mul,Watch.read,real_inner_comm,h] at t
  rw [slice,perp,t,perp]
  abel

theorem support (h : u.foot Z = Z) (v : Site R3) (N : R3) :
    inner ℝ N (perp u (v.foot Z)) = -inner ℝ (slice u N) (perp v Z) := by
  rw [back h,inner_neg_right,dot,slice,inner_sub_right,real_inner_smul_right,
    real_inner_comm N u.u,mul_comm]

theorem width (h : u.foot Z = Z) (v : Site R3) : ‖perp u (v.foot Z)‖ ≤ ‖perp v Z‖ := by
  have t := Arena.closest u (v.foot Z) Z
  rw [h,dist_comm Z] at t
  simpa only [perp,dist_eq_norm] using t

theorem reading (u : Site R3) (b : Sphere v) :
    Watch.read (slice u b.n) v = -(Watch.read v.u u * Watch.read b.n u) := by
  have h : inner ℝ b.n v.u = 0 := by rw [real_inner_comm,b.orth]
  simp only [Watch.read,dot,h,zero_sub]
  rw [real_inner_comm v.u u.u,real_inner_comm u.u b.n,mul_comm]

end
end Voronoi.Bracket
