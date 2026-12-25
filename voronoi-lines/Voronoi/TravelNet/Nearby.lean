import Voronoi.TravelNet.Pivot

/-!
# Comparable representatives around a single vertex
-/

namespace Voronoi.TravelNet

open Finset Exponent Exponent.Count Grouping Synchrony
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] {F : α → α → Prop} {x : α}
variable {P : Edges F → R3} {w : Edges F → ℝ} {e f k : Edges F}
variable {B q n : ℕ} {S : Finset (Edges F)} {g : Edges F → Edges F}

def around (g : Edges F → Edges F) (x : α) := (univ.filter (touches x)).image g

theorem mem (h : touches x e) : g e ∈ around g x := mem_image_of_mem _
  (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem nearby (p : Data P w) (t : Net univ S (key P w) w w g) (u : touches x e) (h : k ∈ around g x) :
    k ∈ S ∧ w e ≤ 256*w k ∧ dist (key P w k) (key P w e) ≤ 201*w e := by
  obtain ⟨f,y,rfl⟩ := mem_image.mp h
  have v := (mem_filter.mp y).2
  have a := pivot p t f
  refine ⟨t.chosen _ (mem_univ _),by linarith only [a.hi,p.small u v],?_⟩
  have c := t.close f (mem_univ _)
  rw [dist_comm] at c
  linarith only [dist_triangle (key P w (g f)) (key P w f) (key P w e),
    c,p.dist v u,a.lo,p.small v u,p.pos e]

theorem separated (p : Data P w) (t : Net univ S (key P w) w w g) (u : touches x e)
    (h : k ∈ around g x) (v : f ∈ around g x) (ne : k ≠ f) :
    w e/1000000 ≤ dist (key P w k) (key P w f) := by
  obtain ⟨a,b,_⟩ := nearby p t u h
  linarith only [b,t.sep k a f (nearby p t u v).1 ne,p.pos e]

end
end Voronoi.TravelNet
