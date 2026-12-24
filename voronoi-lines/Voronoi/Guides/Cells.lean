import Voronoi.Markers.Count

/-!
# A bounded set of cells around each stored point and length
-/

namespace Voronoi.Guides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions ShortPairs Tables Beacons Markers
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}
variable {P Q W : Node f} {O : R3} {L : ℝ} {w : Node f → ℕ}

def cells (f : SpatialTree.Levels X) (O : R3) (L : ℝ) :=
  univ.filter fun A : Node f => A.radius ≤ L ∧ L ≤ 100*A.radius ∧ dist A.center O ≤ 7*L

theorem mem_cells : P ∈ cells f O L ↔
    P.radius ≤ L ∧ L ≤ 100*P.radius ∧ dist P.center O ≤ 7*L := by
  simp only [cells,mem_filter,mem_univ,true_and]

theorem number (pack : Spatial.Packing (R3 × ℝ) 1600 D) (f : SpatialTree.Levels X)
    (O : R3) (L : ℝ) : (cells f O L).card ≤ D*2 := by
  rcases (cells f O L).eq_empty_or_nonempty with h|⟨A,h⟩
  · rw [h,card_empty]
    exact Nat.zero_le _
  have pl := A.pos.trans_le (mem_cells.mp h).1
  let T := (cells f O L).image Node.location
  rw [← card_image_of_injective _ Node.inj]
  have sep : Anchors.Separate T (L/200) := by
    intro x hx y hy d
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨C,_,rfl⟩ := mem_image.mp hy
    change L/200 ≤ dist B C
    linarith only [(mem_cells.mp hb).2.1,Node.small (show B ≠ C from fun e => d (congrArg _ e))]
  refine sep.local_count pack (by positivity) (O,0) Subset.rfl ?_
  intro p hp
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hp
  obtain ⟨u,_,l⟩ := mem_cells.mp hb
  rw [Prod.dist_eq,Real.dist_eq]
  change max (dist B.center O) |B.radius-0| ≤ _
  rw [sub_zero,abs_of_pos B.pos]
  exact max_le (by linarith only [l,pl]) (by linarith only [u,pl])

end
end Voronoi.Guides
