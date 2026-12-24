import Voronoi.SpatialTree.Levels

/-!
# The order on all cells, including repeated cells at different scales
-/

namespace Voronoi.SpatialTree

open Finset Exponent Exponent.Count Exponent.Spatial Log Anchors
open scoped Classical
noncomputable section

variable {E ι α β γ δ : Type} [MetricSpace E] {S : Finset E} {x y z : E}
variable {K a b R : ℝ} {D B h n m t u j k r : ℕ}

@[ext] structure Node {S : Finset E} (f : Levels S) where
  height : ℕ
  center : E
  top : height ≤ f.top
  occurs : ∃ x ∈ S, f.point height x = center

def Levels.node (f : Levels S) (hx : x ∈ S) (ht : t ≤ f.top) : Node f :=
  ⟨t,f.point t x,ht,x,hx,rfl⟩

namespace Node

variable {f : Levels S} {A B C : Node f}

def rep (A : Node f) := Classical.choose A.occurs

theorem mem (A : Node f) : A.rep ∈ S := (Classical.choose_spec A.occurs).1

theorem point (A : Node f) : f.point A.height A.rep = A.center := (Classical.choose_spec A.occurs).2

theorem inside (A : Node f) : A.center ∈ S := A.point ▸ f.sub A.height _ A.mem

instance : Fintype (Node f) :=
  Fintype.ofInjective
    (fun A : Node f => ((⟨A.height,Nat.lt_succ_of_le A.top⟩ : Fin (f.top+1)),(⟨A.center,A.inside⟩ : ↥S)))
    (fun _ _ h => Node.ext (congrArg (fun z => z.1.val) h) (congrArg (fun z => z.2.val) h))

instance : PartialOrder (Node f) where
  le A B := B.height ≤ A.height ∧ f.point A.height B.rep = f.point A.height A.rep
  le_refl _ := ⟨le_rfl,rfl⟩
  le_trans _ _ _ l r := ⟨r.1.trans l.1,(f.coarser l.1 r.2).trans l.2⟩
  le_antisymm A B l r := by
    have e := le_antisymm r.1 l.1
    refine Node.ext e ?_
    rw [← A.point,← l.2,e,B.point]

theorem le : A ≤ B ↔ B.height ≤ A.height ∧ f.point A.height B.rep = f.point A.height A.rep :=
  Iff.rfl

theorem higher (h : A ≤ B) : B.height ≤ A.height := (le.mp h).1

theorem same (h : A ≤ B) : f.point A.height B.rep = A.center := (le.mp h).2.trans A.point

theorem compare (x : A ≤ C) (y : B ≤ C) (l : B.height ≤ A.height) : A ≤ B :=
  ⟨l,(f.coarser l (le.mp y).2.symm).trans (le.mp x).2⟩

theorem chain (x : A ≤ C) (y : B ≤ C) : A ≤ B ∨ B ≤ A :=
  (le_total _ _).imp (compare x y) (compare y x)

theorem ht (h : A < B) : B.height < A.height :=
  (higher h.le).lt_of_not_ge fun l => h.not_ge (compare le_rfl h.le l)

theorem ancestors (x : A ≤ C) (y : B ≤ C) (e : A.height = B.height) : A = B :=
  le_antisymm (compare x y e.ge) (compare y x e.le)

theorem ancestor (A : Node f) (l : A.height ≤ t) (h : t ≤ f.top) :
    f.node A.mem h ≤ A :=
  ⟨l,(f.node A.mem h).point.symm⟩

theorem subtree (hx : x ∈ S) (h : t ≤ f.top) (l : t ≤ u) (k : u ≤ f.top) :
    f.node hx k ≤ f.node hx h :=
  ⟨l,(f.coarser l (f.node hx h).point).trans (f.node hx k).point.symm⟩

theorem joint (A B : Node f) : ∃ C : Node f, C ≤ A ∧ C ≤ B :=
  ⟨f.node A.mem le_rfl,A.ancestor A.top le_rfl,
    B.top,(f.same _ B.mem _ A.mem).trans (f.node A.mem le_rfl).point.symm⟩

theorem close (h : A ≤ B) : dist A.center B.center ≤ 2*f.scale A.height := by
  rw [← same h,← B.point]
  exact f.travel _ _ (higher h) _ B.mem

end Node

end
end Voronoi.SpatialTree
