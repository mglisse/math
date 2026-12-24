import Voronoi.Bracket.Support

/-!
# Using the two bracketing observations at the middle station
-/

namespace Voronoi.Bracket

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Watch Bearing
variable {u v : Site R3} {Z N P X Y U : R3}
variable {s c P₀ r T J W H M δ α β ε ξ σ ρ : ℝ} {a : Sphere u} {b : Sphere v}
open Arena
variable {f : Frame R3} {A B C D G L ω : ℝ}

def Separate (u v : Site R3) (Z : R3) := ‖u.u-v.u‖ = 0 → ‖perp v Z‖ ≠ 0

theorem middle (a : Sphere u) (x : Framed f C u) (y : Framed f C v)
    (t : Aim f C D a.n β) (h : u.foot Z = Z) (miss : a.Safe v) (q : |ε| = 1)
    (l : 100*M ≤ a.r*β) (m : ‖perp v Z‖ ≤ M) (w : 100*|a.shift Z| ≤ a.r*β)
    (o : β*‖u.u-v.u‖ ≤ 4*(ε*(inner ℝ a.n u.u-inner ℝ a.n v.u)))
    (d : Regular f C D (perp v Z)) (k : Separate u v Z)
    (p : Side f A B α u v Z X M ε) (r : Side f G L ω u v Z Y M ε)
    (g : 10*α ≤ β) (j : 10*β ≤ ω) :
    -(10*M) ≤ ε*a.shift Z := by
  have b := Bearing.cone t
  have i := between p.cone b r.cone g j p.frame p.orth a.orth r.orth
  have z := interpolate i p.supports r.supports
  have e : inner ℝ a.n u.u = 0 := by rw [real_inner_comm,a.orth]
  rw [e,zero_sub,mul_neg,←neg_mul] at o
  have s := gap x y
  exact inside a.pos t.pos (norm_nonneg _) (norm_nonneg _) s
    (by linarith only [l,m]) w ((norm_nonneg _).trans m)
    (d.large (offset y Z) b) o q (Watch.align u v s).1 z k (a.point miss h)

end
end Voronoi.Bracket
