import Voronoi.Bracket.Offset

/-!
# A linear bound for the projected normal at either outside observation
-/

namespace Voronoi.Bracket

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Watch Bearing
variable {u v : Site R3} {Z N P X Y U : R3}
variable {s c P₀ r T J W H M δ α β ε ξ σ ρ : ℝ} {a : Sphere u} {b : Sphere v}

def Supports (N P : R3) (v : Site R3) (M ε : ℝ) :=
  -inner ℝ N P ≤ 2*M*((-ε)*Watch.read N v)

theorem project (b : Sphere v) (u : Site R3) (h : u.foot Z = Z)
    (miss : b.Safe u) (k : ‖v.u-u.u‖ ≤ 1) (p : 0 < α) (y : |ε| = 1)
    (z : 2*dist b.q Z ≤ M) (l : 100*M ≤ b.r*α)
    (o : α*‖v.u-u.u‖ ≤ 4*(ε*Watch.read b.n u))
    (d : α*‖perp v Z‖ ≤ 4*|inner ℝ (slice u b.n) (perp v Z)|) :
    Supports (slice u b.n) (perp v Z) v M ε := by
  have t := outside b.pos p (norm_nonneg _) (norm_nonneg _) k
    (by linarith only [close b Z,z,l,norm_nonneg (perp v Z)]) l ((shift b Z).trans z)
    d o y (Watch.align v u k).1 (obstacle b miss h)
  rw [Supports,reading]
  linarith only [t]

theorem interpolate (t : Between X N Y)
    (x : Supports X P v M ε) (y : Supports Y P v M ε) :
    Supports N P v M ε := by
  have z (R : R3) : Supports R P v M ε ↔
      inner ℝ R ((2*M*ε) • v.u - P) ≤ 0 := by
    rw [Supports,Watch.read,inner_sub_right,real_inner_smul_right]
    constructor <;> intro h <;> linarith only [h]
  exact (z N).mpr (t _ ((z X).mp x) ((z Y).mp y))

end
end Voronoi.Bracket
