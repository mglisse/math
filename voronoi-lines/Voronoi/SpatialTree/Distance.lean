import Voronoi.SpatialTree.Nodes

/-!
# Measuring a cell by its center and its scale
-/

namespace Voronoi.SpatialTree

open Finset Exponent Exponent.Count Exponent.Spatial Log Anchors
open scoped Classical
noncomputable section

variable {E ι α β γ δ : Type} [MetricSpace E] {S : Finset E} {x y z : E}
variable {K a b R : ℝ} {D B h n m t u j k r : ℕ}

namespace Node

variable {f : Levels S} {A B C : Node f}

def radius (A : Node f) := f.scale A.height

def location (A : Node f) : E × ℝ := (A.center,A.radius)

theorem inj : Function.Injective (location (f:=f)) :=
  fun _ _ h => Node.ext (f.strict.injective (congrArg Prod.snd h)) (congrArg Prod.fst h)

instance : MetricSpace (Node f) := MetricSpace.induced location inj inferInstance

theorem dist_nodes (A B : Node f) :
    dist A B = max (dist A.center B.center) |A.radius - B.radius| := by
  change dist A.location B.location = _
  rw [Prod.dist_eq,Real.dist_eq]
  rfl

theorem packing (p : Packing (E × ℝ) K D) : Packing (Node f) K D := by
  intro ℓ a pa x T inside sep
  rw [← card_image_of_injective T inj]
  refine p ℓ a pa x.location _ ?_ ?_
  · intro y h
    obtain ⟨z,m,rfl⟩ := mem_image.mp h
    exact inside z m
  intro U sub card
  obtain ⟨V,l,rfl⟩ := subset_image_iff.mp sub
  rw [card_image_of_injective _ inj] at card
  exact (sep V l card).trans (mul_le_mul_of_nonneg_left (width_le (nonneg _) (fun y hy z hz =>
    dist_le (mem_image_of_mem location hy) (mem_image_of_mem location hz))) (by norm_num))

theorem pos (A : Node f) : 0 < A.radius := f.pos _

theorem gap (l : A.height < B.height) : 16*A.radius ≤ B.radius := f.jump l

theorem distant (h : A.height = B.height) (ne : A ≠ B) : A.radius ≤ dist A.center B.center := by
  have n : f.point A.height A.rep ≠ f.point A.height B.rep := by
    rw [A.point,h,B.point]
    exact fun e => ne (Node.ext h e)
  have w := f.apart A.height _ A.mem _ B.mem n
  rw [A.point,h,B.point,← h] at w
  exact w

theorem apart (ha : t ≤ A.height) (hb : t ≤ B.height) (ne : A ≠ B) :
    f.scale t ≤ dist A B := by
  rw [dist_nodes]
  rcases lt_trichotomy A.height B.height with l|l|l
  · apply (f.grow ha).trans
    apply le_max_of_le_right
    change A.radius ≤ _
    exact (by linarith only [gap l,A.pos] : A.radius ≤ -(A.radius-B.radius)).trans (neg_le_abs _)
  · exact (f.grow ha).trans (le_max_of_le_left (distant l ne))
  apply (f.grow hb).trans
  apply le_max_of_le_right
  change B.radius ≤ _
  exact (by linarith only [gap l,B.pos] : B.radius ≤ A.radius-B.radius).trans (le_abs_self _)

theorem small (ne : A ≠ B) : A.radius ≤ 2*dist A B := by
  rcases le_or_gt A.height B.height with h|h
  · have l : A.radius ≤ dist A B := apart le_rfl h ne
    linarith only [l,A.pos]
  rw [dist_nodes]
  have z := (le_abs_self (A.radius-B.radius)).trans
    (le_max_right (dist A.center B.center) _)
  linarith only [z,gap h,B.pos]

theorem near (l : A ≤ B) : dist A B ≤ 2*A.radius := by
  have r : B.radius ≤ A.radius := f.grow (higher l)
  rw [dist_nodes]
  exact max_le (close l) (abs_le.mpr ⟨by linarith only [r,A.pos],by linarith only [A.pos,B.pos]⟩)

end Node

end
end Voronoi.SpatialTree
