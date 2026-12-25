import Voronoi.RowPlanes.Separate

/-!
# A polynomial choice between the two geometric tests
-/

namespace Voronoi.RowPlanes

open Finset SpatialTree Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Copies TwoScales Early RowScales
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i : Finset S.label} {x y u v z : S.label}
variable {O : R3} {L R a b : ℝ} {D n q k m h B : ℕ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {P Q : Node f} {w : Node f → ℕ}
variable {F G : S.label → S.label → Prop} {V : Motion χ}
variable {U : Finset S.label → ℝ} {l : Finset S.label → S.label → S.label → ℝ}
variable {good : Finset S.label → S.label → S.label → Prop}

variable {r : Rows S f U l good F n} {s : Rows S f U l good G m}

variable {p : Early.Visit S f U l good x y}

theorem either (o : Branches.Traversal w) (u : Ordered w r) (pr : 1 ≤ R)
    (pack : Spatial.Packing (R3 × ℝ) (64*ratio 32 R+2) D)
    (sz : width D m q ≤ n)
    (test : Early.Test S U l good R q B) :
    Planes S F m ∨ Price id (fun x _ => x) F B := by
  by_cases a : ∃ x y, F x y
  case neg => exact .inr (Price.empty fun x y g => a ⟨x,y,g⟩)
  obtain ⟨x,y,h⟩ := a
  let e : Edge F := ⟨(x,y),h⟩
  letI : Nonempty (Edge F) := ⟨e⟩
  obtain ⟨t,p⟩|p := shared o u pr pack sz test (isometry (S.L e.val.1))
    (station r e) (fun i => close r i e (.inl rfl))
  · exact .inl (planes e p)
  exact .inr p

end
end Voronoi.RowPlanes
