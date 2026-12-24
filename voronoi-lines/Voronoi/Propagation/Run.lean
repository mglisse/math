import Voronoi.Canopy.Net
import Voronoi.Watch.Outcome

/-!
# A run of small changes stays in one spatial cell
-/

namespace Voronoi.Propagation

open Finset SpatialTree Exponent Canopy Watch Relation
open scoped Classical
noncomputable section

variable {ι : Type} {i j k : ι} {g : Net R3} {p q : ι → R3} {u v : Site R3}
variable {s e d : ι → ℝ} {a b B T ε : ℝ} {r : ι → ι → Prop}

/-- The proxy p can differ from the actual contact q, but only
by a controlled multiple of the scale of this particular change. -/
def Link (g : Net R3) (p q : ι → R3) (i j : ι) (b : ℝ) :=
  dist (p i) (q i) ≤ 100*b ∧ dist (p j) (q j) ≤ 100*b ∧
  ∃ A : g.Cell, A.radius ≤ b ∧ A ≤ g.leaf (p i) ∧ A ≤ g.leaf (p j)

namespace Link

theorem symm (h : Link g p q i j b) : Link g p q j i b := by
  obtain ⟨l,r,A,t,x,y⟩ := h
  exact ⟨r,l,A,t,y,x⟩

theorem grow (h : Link g p q i j a) (l : a ≤ b) : Link g p q i j b := by
  obtain ⟨x,y,A,t,u,v⟩ := h
  exact ⟨x.trans (by gcongr),y.trans (by gcongr),A,t.trans l,u,v⟩

theorem trans (h : Link g p q i j b) (l : Link g p q j k b) :
    Link g p q i k b := by
  obtain ⟨x,_,A,t,u,v⟩ := h
  obtain ⟨_,y,D,w,z,p⟩ := l
  refine ⟨x,y,?_⟩
  rcases Node.chain v z with a|a
  · exact ⟨A,t,u,a.trans p⟩
  · exact ⟨D,w,a.trans u,p⟩

theorem near (h : Link g p q i j b) (m : p i ∈ g.S) (n : p j ∈ g.S) :
    dist (q i) (q j) ≤ 204*b := by
  obtain ⟨x,y,A,t,u,v⟩ := h
  linarith only [x,y,t,g.inside u m v n,dist_triangle_left (q i) (q j) (p i),
    dist_triangle (p i) (p j) (q j)]

theorem of_nodes {A D : g.Cell} {z : R3}
    (x : dist (p i) (q i) ≤ 100*b) (y : dist (p j) (q j) ≤ 100*b)
    (u : A ≤ g.leaf (p i)) (v : D ≤ g.leaf (p j))
    (l : A.radius ≤ b) (h : D.radius ≤ b)
    (w : A ≤ g.leaf z) (t : D ≤ g.leaf z) : Link g p q i j b := by
  rcases Node.chain w t with a|a
  · exact ⟨x,y,A,l,u,a.trans v⟩
  · exact ⟨x,y,D,h,a.trans u,v⟩

end Link

end
end Voronoi.Propagation
