import Voronoi.Flank.Product

/-!
# An empty sphere tested against the far line of an earlier observation
-/

namespace Voronoi.Flank

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Watch Steering
variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}

structure View (X : Sphere u) (v : Site R3) (d h α : ℝ) : Prop where
  dia : 0 < d
  height : 0 < h
  pos : 0 < α
  thin : h ≤ d
  tie : X.Tied v
  short : X.len v ≤ d
  offset : ‖perp v X.q‖ ≤ h
  parallel : 4*gap u v ≤ 1
  long : d ≤ 4*(X.r*|read X.n v|)
  force : X.r*α*h ≤ 10^90*d^2

theorem View.amount (s : View X v d h α) (a : A.Safe v)
    (g : Sound X.r d α (turn X A) |read A.n v|) :
    A.r*|read A.n v| ≤ 10^97*d+10*dist X.q A.q := by
  have t := A.obstacle X s.tie a
  rw [A.shift_norm X.onLine,norm_sub_rev A.q X.q,←dist_eq_norm] at t
  have y := g.estimate s.dia X.pos (norm_nonneg _) s.height.le s.force
    (norm_nonneg _) s.short s.offset
  have k : ‖u.u-v.u‖ ≤ 1 := by
    change gap u v ≤ 1
    linarith only [s.parallel]
  refine Flank.amount s.dia A.pos (g.positive s.dia X.pos) dist_nonneg
    (add_nonneg (norm_nonneg _) (mul_nonneg dist_nonneg (norm_nonneg _)))
    (add_le_add (s.offset.trans s.thin) (mul_le_of_le_one_right dist_nonneg k)) y ?_
  rw [mul_pow,sq_abs,←mul_pow]
  exact t

end
end Voronoi.Flank
