import Voronoi.Guides.Cells

/-!
# Choosing an ancestor that meets the guide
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

/-- Stop at the first scale large enough. This makes the selected
cell no higher than any proposed upper endpoint. -/
theorem height (l : P.radius ≤ L) (u : P.height ≤ Q.height) (b : L ≤ 100*Q.radius) :
    ∃ Z : Node f, Z ≤ P ∧ Z.height ≤ Q.height ∧ Z.radius ≤ L ∧ L ≤ 100*Z.radius := by
  have some : ∃ h, P.height ≤ h ∧ L ≤ 100*f.scale h := ⟨Q.height,u,b⟩
  have d := Nat.find_spec some
  have e : Nat.find some ≤ Q.height := Nat.find_min' some ⟨u,b⟩
  refine ⟨_,P.ancestor d.1 (e.trans Q.top),e,?_,d.2⟩
  change f.scale (Nat.find some) ≤ L
  rcases d.1.eq_or_lt with h|h
  · rw [← h]; exact l
  obtain ⟨z,v⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find some ≠ 0 by omega)
  have w : 100*f.scale z < L := lt_of_not_ge fun r =>
    Nat.find_min some (show z < Nat.find some by omega) ⟨by omega,r⟩
  rw [v,f.step]
  linarith only [w,f.pos z]

theorem selected (l : P.radius ≤ L) (u : P.height ≤ Q.height) (b : L ≤ 100*Q.radius)
    (d : dist P.center O ≤ 5*L) :
    ∃ Z ∈ cells f O L, Z ≤ P ∧ Z.height ≤ Q.height := by
  obtain ⟨Z,h,e,v,c⟩ := height l u b
  refine ⟨Z,mem_cells.mpr ⟨v,c,?_⟩,h,e⟩
  have w : dist Z.center P.center ≤ 2*Z.radius := Node.close h
  linarith only [w,v,d,dist_triangle Z.center P.center O]

theorem anywhere (l : P.radius ≤ L) (b : L ≤ 100*Q.radius)
    (d : dist P.center O ≤ 5*L) :
    ∃ Z ∈ cells f O L, Z ≤ P := by
  have e : Q.radius ≤ (f.node P.mem le_rfl).radius := f.grow Q.top
  obtain ⟨Z,h,m,_⟩ := selected l (Q:=f.node P.mem le_rfl) P.top (by linarith only [b,e]) d
  exact ⟨_,h,m⟩

end
end Voronoi.Guides
