import Voronoi.Early.Bands

/-!
# A block with a close contact in each row
-/

namespace Voronoi.Early

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Copies SpatialTree TwoScales
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i : Finset S.label} {x y u v z : S.label}
variable {O : R3} {L R a b : ℝ} {D n q k m h B : ℕ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {P Q : Node f} {w : Node f → ℕ}
variable {F G : S.label → S.label → Prop} {V : Motion χ}
variable {U : Finset S.label → ℝ} {l : Finset S.label → S.label → S.label → ℝ}
variable {good : Finset S.label → S.label → S.label → Prop}

variable {r : Rows S f U l good F n} {s : Rows S f U l good G m}

variable {t : Fin m → Fin k → Fin n} {d : Annuli m (ratio 32 R)}

def Stuck (r : Rows S f U l good F n) (O : R3) (t : Fin m → Fin k → Fin n)
    (j : Fin m) (x y : S.label) :=
  ∃ h : F x y, ∀ s, (r (t j s) ⟨(x,y),h⟩).stays O

def Free (r : Rows S f U l good F n) (O : R3) (t : Fin m → Fin k → Fin n)
    (x y : S.label) :=
  F x y ∧ ¬ ∃ j, Stuck r O t j x y

theorem stuck (o : Branches.Traversal w) (u : Ordered w r) (pr : 1 ≤ R)
    (pack : Spatial.Packing (R3 × ℝ) (64*ratio 32 R+2) D)
    (sz : Strips.steps D q ≤ k)
    (test : Test S U l good R q B) (O : R3) (j : Fin m) (v : StrictMono (t j)) :
    Price id (fun x _ => x) (Stuck r O t j) B := by
  have sub : Less (Stuck r O t j) F := fun _ _ g => g.choose
  apply inner (O:=O) o (restricted u sub v) pr pack sz test
  intro s e
  exact e.property.choose_spec s

theorem escaped (e : Edge (Free r O t)) (j : Fin m) :
    ∃ i, ¬ (r (t j i) ⟨e.val,e.property.1⟩).stays O := by
  by_contra! h
  exact e.property.2 ⟨j,e.property.1,h⟩

end
end Voronoi.Early
