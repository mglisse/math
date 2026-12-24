import Voronoi.SpatialTree.Grid
import Voronoi.Postorder.Cells

/-!
# Two orders on the same cells
-/

namespace Voronoi.SpatialTree

open Finset Exponent Exponent.Count Exponent.Spatial Log Anchors
open scoped Classical
noncomputable section

variable {E ι α β γ δ : Type} [MetricSpace E] {S : Finset E} {x y z : E}
variable {K a b R : ℝ} {D B h n m t u j k r : ℕ}

def reverseRank [Fintype γ] [LinearOrder δ] (r : γ → δ) (x : γ) :=
  (univ.filter fun y => r x ≤ r y).card

theorem rev_le [Fintype γ] [LinearOrder δ] {r : γ → δ} {x y : γ} :
    reverseRank r x ≤ reverseRank r y ↔ r y ≤ r x := by
  refine ⟨fun h => ?_,fun h => card_le_card (fun _ m =>
    mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp m).2⟩)⟩
  by_contra! p
  apply h.not_gt
  apply card_lt_card
  refine ⟨fun _ m => mem_filter.mpr ⟨mem_univ _,p.le.trans (mem_filter.mp m).2⟩,?_⟩
  intro s
  exact p.not_ge (mem_filter.mp (s (mem_filter.mpr ⟨mem_univ x,le_rfl⟩))).2

namespace Node

variable {f : Levels S} {A B C : Node f}

def descendants (A : Node f) := univ.filter (A ≤ ·)

theorem member : B ∈ descendants A ↔ A ≤ B := by simp [descendants]

theorem subset : descendants B ⊆ descendants A ↔ A ≤ B :=
  ⟨fun h => member.mp (h (member.mpr le_rfl)),fun h _ m => member.mpr (h.trans (member.mp m))⟩

def family (f : Levels S) := (univ : Finset (Node f)).image descendants

theorem cell (A : Node f) : descendants A ∈ family f := mem_image_of_mem _ (mem_univ _)

def Blocks (p : Node f → ℕ) :=
  ∀ A B C X, A ≤ B → A ≤ C → p B ≤ p X → p X ≤ p C → A ≤ X

variable {p : Node f → ℕ}

theorem Blocks.reverse (h : Blocks p) : Blocks (reverseRank p) :=
  fun A B C X l r b c => h A C B X r l (rev_le.mp c) (rev_le.mp b)

theorem Blocks.nest (h : Blocks p) : Postorder.Tree univ (family f) p := by
  constructor
  · intro U u
    obtain ⟨A,_,rfl⟩ := mem_image.mp u
    exact ⟨⟨A,member.mpr le_rfl⟩,subset_univ _⟩
  · intro U V u v x a b
    obtain ⟨A,_,rfl⟩ := mem_image.mp u
    obtain ⟨B,_,rfl⟩ := mem_image.mp v
    exact (chain (member.mp a) (member.mp b)).symm.imp subset.mpr subset.mpr
  intro U u x y z a _ b l r
  obtain ⟨A,_,rfl⟩ := mem_image.mp u
  exact member.mpr (h A x z y (member.mp a) (member.mp b) l r)

def walk (p : Node f → ℕ) := reverseRank (fun A => Postorder.key p (descendants A))

theorem walk_le (l : walk p A ≤ walk p B) :
    Postorder.key p (descendants B) ≤ Postorder.key p (descendants A) := by
  exact (rev_le (r:=fun Y => Postorder.key p (descendants Y)) (x:=A) (y:=B)).mp l

theorem Blocks.traverse (h : Blocks p) : Branches.Traversal (walk p) := by
  constructor
  · intro A B e
    apply rev_le.mpr
    rcases e.eq_or_lt with rfl|s
    · exact le_rfl
    exact (Postorder.key_lt p ⟨subset.mpr s.le,fun k => s.not_ge (subset.mp k)⟩).le
  intro A B C q l r
  exact subset.mp (h.nest.between (cell C) (cell B) (cell A) (subset.mpr q)
    (walk_le r) (walk_le l))

theorem witness (l : walk p A ≤ walk p B) : ∃ X, A ≤ X ∧ p B ≤ p X := by
  obtain ⟨X,m,e⟩ := exists_mem_eq_sup (descendants A) ⟨A,member.mpr le_rfl⟩ p
  exact ⟨X,member.mp m,(le_sup (f:=p) (member.mpr (le_refl B))).trans
    ((Postorder.key_mono (walk_le l)).trans_eq e)⟩

theorem walks (f : Levels S) : ∃ w v : Node f → ℕ, Branches.Walks w v := by
  obtain ⟨p,h⟩ := Anchors.order (grid f)
  have b : Blocks p := fun _ _ _ _ l r => interval h l r
  refine ⟨_,_,b.traverse,b.reverse.traverse,?_⟩
  intro A B l r
  obtain ⟨X,m,x⟩ := witness l
  obtain ⟨Y,n,y⟩ := witness r
  exact b A Y X B n m (rev_le.mp y) x

end Node

end
end Voronoi.SpatialTree
