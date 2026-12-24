import Voronoi.Schedules.Leaves
import Mathlib.Data.Finset.Sum
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Acyclicity for the Mathlib bipartite graph
-/

namespace Voronoi.Schedules

open Finset
open scoped Classical
noncomputable section

variable {X Y Z W : Type} {E : X → Y → Prop} {S : Finset X} {T : Finset Y}

open SimpleGraph

/-- The bipartite simple graph of a relation. -/
def graph (E : X → Y → Prop) : SimpleGraph (X ⊕ Y) where
  Adj v w := match v,w with
    | .inl x,.inr y | .inr y,.inl x => E x y
    | _,_ => False
  symm v w := by cases v <;> cases w <;> exact id
  loopless := ⟨fun v => by cases v <;> exact id⟩

theorem on_cycle [DecidableEq X] {G : SimpleGraph X} {v : X} {p : G.Walk v v}
    (h : p.IsCycle) (x : X) (m : x ∈ p.support.toFinset) :
    Two p.support.toFinset (G.Adj x) := by
  have b := List.mem_toFinset.mp m
  have g := h.rotate b
  refine ⟨(p.rotate b).snd,?_,(p.rotate b).penultimate,?_,g.snd_ne_penultimate,
    Walk.adj_snd g.not_nil,(Walk.adj_penultimate g.not_nil).symm⟩ <;>
    exact List.mem_toFinset.mpr ((p.mem_support_rotate_iff b).mp (Walk.getVert_mem_support ..))

theorem Forest.acyclic (h : Forest E) : (graph E).IsAcyclic := by
  intro v p q
  let U := p.support.toFinset
  have l (x) (a : x ∈ U.toLeft) : Two U.toRight (E x) := by
    obtain ⟨y,b,z,c,n,r,t⟩ := on_cycle q (.inl x) (mem_toLeft.mp a)
    cases y with
    | inl => exact False.elim r
    | inr y =>
      cases z with
      | inl => exact False.elim t
      | inr z => exact ⟨y,mem_toRight.mpr b,z,mem_toRight.mpr c,fun f => n (f ▸ rfl),r,t⟩
  have r (y) (a : y ∈ U.toRight) : Two U.toLeft (fun x => E x y) := by
    obtain ⟨x,b,z,c,n,r,t⟩ := on_cycle q (.inr y) (mem_toRight.mp a)
    cases x with
    | inr => exact False.elim r
    | inl x =>
      cases z with
      | inr => exact False.elim t
      | inl z => exact ⟨x,mem_toLeft.mpr b,z,mem_toLeft.mpr c,fun f => n (f ▸ rfl),r,t⟩
  refine h _ _ ?_ l r
  have a : v ∈ U := List.mem_toFinset.mpr p.start_mem_support
  rcases v with x|y
  · obtain ⟨y,e,_⟩ := l x (mem_toLeft.mpr a)
    exact ⟨y,e⟩
  · exact ⟨y,mem_toRight.mpr a⟩

end
end Voronoi.Schedules
