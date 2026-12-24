import Voronoi.SpatialTree.Rings

/-!
# Comparing cell radii on either side of a gap
-/

namespace Voronoi.Horizon

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι γ : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B C : Node f}
variable {K a b c r R : ℝ} {D n m h : ℕ} {u v t : Fin n}
variable {w : Node f → ℕ} {x : E}

/-- The extra coordinate in the distance to the spatial origin
bounds the radius of a cell in a positive annulus. -/
theorem small (l : 0 < a) (u : dist A B ∈ Set.Icc a b) :
    A.radius ≤ 2*b ∧ B.radius ≤ 2*b := by
  have n := dist_pos.mp (l.trans_le u.1)
  exact ⟨(Node.small n).trans (mul_le_mul_of_nonneg_left u.2 (by norm_num)),
    (Node.small n.symm).trans (by rw [dist_comm]; exact mul_le_mul_of_nonneg_left u.2 (by norm_num))⟩

theorem origin (l : 0 < a) (u : dist A B ∈ Set.Icc a b)
    (p : dist A.center x ≤ 100*A.radius) : dist x B.center ≤ 201*b := by
  have z := u.2
  rw [Node.dist_nodes,max_le_iff] at z
  linarith only [z.1,(small l u).1,p,dist_triangle_left x B.center A.center]

/-- A point common to two enlarged cells makes the larger annular
distance a lower bound, up to a constant, for the later cell radius. -/
theorem larger (l : 0 < a) (u : dist A B ∈ Set.Icc a b)
    (p : dist A.center x ≤ 100*A.radius) (q : dist C.center x ≤ 100*C.radius)
    (z : c ≤ dist C B) (g : 1000*b ≤ c) : c ≤ 200*C.radius := by
  have pos := l.trans_le (u.1.trans u.2)
  rw [Node.dist_nodes,le_max_iff,le_abs] at z
  rcases z with t|t|t
  · linarith only [t,g,q,origin l u p,dist_triangle C.center x B.center,pos]
  · linarith only [t,C.pos,B.pos]
  linarith only [t,g,(small l u).2,C.pos,pos]

def gap (R : ℝ) := 10^6 * R

theorem plenty (h : 1 ≤ R) : 1000 ≤ gap R := by unfold gap; linarith only [h]

theorem scale (p : 0 ≤ a) (l : r ≤ 201*a) (h : 1 ≤ R) (u : c ≤ 200*b)
    (z : gap R*a ≤ c) : R*r ≤ b := by
  unfold gap at z
  have d := zero_le_one.trans h
  linarith only [mul_le_mul_of_nonneg_left l d,z,u,mul_nonneg d p]

end
end Voronoi.Horizon
