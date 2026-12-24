import Voronoi.Bracket.Project

/-!
# What a bracketing observation supplies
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

theorem gap (x : Framed f A u) (y : Framed f A v) :
    ‖u.u-v.u‖ ≤ 1 := by
  rw [←dist_eq_norm]
  have t := dist_triangle_right u.u v.u f.e
  simp only [dist_eq_norm] at t ⊢
  linarith only [x.axis,y.axis,Bearing.small,t]

structure Side (f : Frame R3) (A B α : ℝ) (u v : Site R3) (Z N : R3)
    (M ε : ℝ) : Prop where
  frame : Framed f A u
  cone : Cone f A B N α
  orth : inner ℝ u.u N = 0
  supports : Supports N (perp v Z) v M ε

theorem side (b : Sphere v) (x : Framed f A u) (y : Framed f A v)
    (t : Aim f A B b.n α) (h : u.foot Z = Z) (miss : b.Safe u) (q : |ε| = 1)
    (w : 2*dist b.q Z ≤ M) (l : 100*M ≤ b.r*α)
    (o : α*‖u.u-v.u‖ ≤ 4*(ε*(inner ℝ b.n u.u-inner ℝ b.n v.u)))
    (d : Regular f A B (perp v Z)) :
    Side f A B α u v Z (slice u b.n) M ε := by
  have g := Bearing.project t x
  refine ⟨x,g,Bearing.orth ..,Bracket.project b u h miss (gap y x) t.pos q w l ?_
    (d.large (offset y Z) g)⟩
  have r : inner ℝ b.n v.u = 0 := by rw [real_inner_comm,b.orth]
  rw [r,sub_zero,norm_sub_rev] at o
  exact o

end
end Voronoi.Bracket
