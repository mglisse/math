import Voronoi.SpatialTree.Distance
import Voronoi.Branches.Tree

/-!
# The partition of the nodes at a given scale
-/

namespace Voronoi.SpatialTree

open Finset Exponent Exponent.Count Exponent.Spatial Log Anchors
open scoped Classical
noncomputable section

variable {E ι α β γ δ : Type} [MetricSpace E] {S : Finset E} {x y z : E}
variable {K a b R : ℝ} {D B h n m t u j k r : ℕ}

namespace Node

variable {f : Levels S} {A B C : Node f}

theorem tree (p : Packing (E × ℝ) 32 D) : Branches.Tree (Node f) (D*2) := by
  refine ⟨joint,fun _ _ _ => chain,?_⟩
  intro A
  let L := univ.filter (fun B : Node f => A ≤ B ∧ B.height+1 = A.height)
  let t := A.height-1
  have high (B) (h : B ∈ L) : B.height = t := by
    have := (mem_filter.mp h).2.2
    unfold t
    omega
  have sep : Separate L (f.scale t) := fun _ h _ k =>
    apart (high _ h).ge (high _ k).ge
  refine ⟨L,sep.local_count (packing p) (f.pos _) A Subset.rfl ?_,?_⟩
  · intro B h
    obtain ⟨l,r⟩ := (mem_filter.mp h).2
    have w := near l
    rw [radius,← r,f.step,high _ h] at w
    rw [dist_comm]
    linarith only [w]
  intro B h
  have g := ht h
  have v : B.height ≤ t := by unfold t; omega
  have u : t < A.height := by unfold t; omega
  let C := f.node B.mem (u.le.trans A.top)
  have l : C ≤ B := ancestor B v _
  have s : A < C := lt_of_le_not_ge (compare h.le l u.le) (fun z => u.not_ge (higher z))
  exact ⟨C,mem_filter.mpr ⟨mem_univ _,s.le,by change t+1 = A.height; unfold t; omega⟩,s,l⟩

def up (t : ℕ) (A : Node f) : Node f :=
  f.node A.mem (max_le A.top (min_le_right t f.top))

theorem up_height (t : ℕ) (A : Node f) : (up t A).height = max A.height (min t f.top) := rfl

theorem up_le (t : ℕ) (A : Node f) : up t A ≤ A := ancestor A (le_max_left _ _) _

theorem up_eq : up t A = B ↔ B ≤ A ∧ B.height = max A.height (min t f.top) := by
  refine ⟨fun h => h ▸ ⟨up_le _ _,up_height _ _⟩,?_⟩
  exact fun h => ancestors (up_le _ _) h.1 h.2.symm

theorem up_self (h : min t f.top ≤ A.height) : up t A = A :=
  up_eq.mpr ⟨le_rfl,(max_eq_left h).symm⟩

theorem up_at (h : A.height ≤ min t f.top) : (up t A).height = min t f.top :=
  max_eq_right h

theorem up_above (h : A ≤ B) : up A.height B = A := by
  rw [up_eq,min_eq_left A.top,max_eq_right (higher h)]
  exact ⟨h,rfl⟩

theorem up_top (l : f.top ≤ t) (A B : Node f) : up t A = up t B := by
  obtain ⟨C,c,d⟩ := joint A B
  have z {X : Node f} (e : C ≤ X) : up t X ≤ C :=
    compare (up_le t X) e (C.top.trans (by rw [up_height,min_eq_right l]; exact le_max_right _ _))
  exact ancestors (z c) (z d) (by
    simp only [up_height,min_eq_right l,max_eq_right A.top,max_eq_right B.top])

theorem up_next (e : up t A = up t B) : up (t+1) A = up (t+1) B := by
  have h (X : Node f) : up (t+1) (up t X) = up (t+1) X := by
    apply up_eq.mpr
    constructor
    · exact compare (up_le _ _) (up_le _ _) (by simp only [up_height]; omega)
    simp only [up_height]
    omega
  rw [← h A,e,h]

end Node

end
end Voronoi.SpatialTree
