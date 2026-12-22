import Voronoi.Endpoint.Rebuild

/-!
# Disjoint connected portions of a split forest
-/

namespace Voronoi.Endpoint

open Finset
open scoped Classical
noncomputable section

variable {ν β : Type} [PartialOrder ν] {u v w z : ν} {d b k R W : ℕ}

/-- The order on the nodes is by inclusion. The root is largest. -/
class IsWood (ν : Type) [PartialOrder ν] : Prop where
  compare : ∀ {u v w : ν}, u ≤ v → u ≤ w → v ≤ w ∨ w ≤ v

/-- A collection of node-disjoint connected portions of the forest.
The top map identifies the root of the portion containing each node. -/
structure Plot (ν : Type) [PartialOrder ν] where
  nodes : Finset ν
  top : ν → ν
  up : ∀ {u}, u ∈ nodes → u ≤ top u
  segment : ∀ {u v}, u ∈ nodes → u ≤ v → v ≤ top u → v ∈ nodes ∧ top v = top u

namespace Plot

variable {F G H : Plot ν} {s : Finset ν}

def roots (F : Plot ν) := F.nodes.image F.top

theorem self (m : u ∈ F.nodes) : F.top u ∈ F.nodes := (F.segment m (F.up m) le_rfl).1

theorem fixed (m : u ∈ F.nodes) : F.top (F.top u) = F.top u :=
  (F.segment m (F.up m) le_rfl).2

theorem mem_roots : u ∈ F.roots ↔ u ∈ F.nodes ∧ F.top u = u := by
  constructor
  · intro h
    obtain ⟨v,m,rfl⟩ := mem_image.mp h
    exact ⟨self m,fixed m⟩
  · rintro ⟨m,e⟩
    exact mem_image.mpr ⟨u,m,e⟩

def Refines (G F : Plot ν) : Prop :=
  G.nodes ⊆ F.nodes ∧ ∀ u ∈ G.nodes, G.top u ≤ F.top u

theorem refl (F : Plot ν) : F.Refines F := ⟨Subset.rfl,fun _ _ => le_rfl⟩

theorem Refines.trans (a : H.Refines G) (b : G.Refines F) : H.Refines F :=
  ⟨a.1.trans b.1,fun u m => (a.2 u m).trans (b.2 u (a.1 m))⟩

def Uniform (F : Plot ν) (f : ν → β) := ∀ u ∈ F.nodes, f u = f (F.top u)

theorem Uniform.eq {f : ν → β} (h : F.Uniform f) (m : u ∈ F.nodes)
    (l : u ≤ v) (r : v ≤ F.top u) : f u = f v := by
  obtain ⟨a,e⟩ := F.segment m l r
  exact (h u m).trans ((h v a).trans (congrArg _ e)).symm

theorem Uniform.sub {f : ν → β} (h : F.Uniform f) (q : G.Refines F) :
    G.Uniform f := fun _ m => h.eq (q.1 m) (G.up m) (q.2 _ m)

def Paths (F : Plot ν) : Prop :=
  ∀ u ∈ F.nodes, ∀ v ∈ F.nodes, F.top u = F.top v → u ≤ v ∨ v ≤ u

theorem Paths.sub (h : F.Paths) (q : G.Refines F) : G.Paths := by
  intro u m v n e
  have a := (F.segment (q.1 m) (G.up m) (q.2 _ m)).2
  have b := (F.segment (q.1 n) (G.up n) (q.2 _ n)).2
  exact h _ (q.1 m) _ (q.1 n) (a.symm.trans ((congrArg _ e).trans b))

def Cost (F : Plot ν) (R W : ℕ) := F.nodes.card ≤ R * (F.roots.card + W)

def Branching (ν : Type) [PartialOrder ν] [Fintype ν] (b : ℕ) :=
  ∀ v : ν, (univ.filter fun u => u ⋖ v).card ≤ b

end Plot

end
end Voronoi.Endpoint
