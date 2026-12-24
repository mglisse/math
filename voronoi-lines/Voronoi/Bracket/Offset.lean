import Voronoi.Bracket.Slice

/-!
# Using the fixed origin on the other line
-/

namespace Voronoi.Bracket

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Watch Bearing
variable {u v : Site R3} {Z N P X Y U : R3}
variable {s c P₀ r T J W H M δ α β ε ξ σ ρ : ℝ} {a : Sphere u} {b : Sphere v}

theorem close (b : Sphere v) (Z : R3) :
    ‖perp v Z‖ ≤ dist b.q Z := by
  have x := Arena.closest v Z b.q
  rw [b.onLine] at x
  rwa [perp,←dist_eq_norm]

theorem shift (b : Sphere v) (Z : R3) :
    |b.shift (v.foot Z)| ≤ 2*dist b.q Z := by
  rw [b.shift_norm (foot v Z),←dist_eq_norm]
  have x := close b Z
  rw [perp,←dist_eq_norm] at x
  linarith only [x,dist_triangle_right b.q (v.foot Z) Z]

theorem obstacle (b : Sphere v) (t : b.Safe u) (h : u.foot Z = Z) :
    2*b.r*(b.shift (v.foot Z)*Watch.read v.u u*Watch.read b.n u +
      -inner ℝ (slice u b.n) (perp v Z)) ≤
      (‖perp v Z‖ + |b.shift (v.foot Z)| * ‖v.u-u.u‖)^2 := by
  have x := b.point t (foot v Z)
  rw [support h] at x
  exact x.trans (pow_le_pow_left₀ (by positivity) (add_le_add (width h v) le_rfl) 2)

end
end Voronoi.Bracket
