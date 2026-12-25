import Voronoi.RowPlanes.Line

/-!
# Visits in disjoint parallel slabs in any sufficiently close direction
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

def Across (S : Sample R3 χ) (F : S.label → S.label → Prop) (N : R3)
    (L H : Fin m → ℝ) :=
  ∀ ⦃x y⦄, F x y → ∀ t, ∃ i, S.Hit i x y ∧
    ∀ z, z = x ∨ z = y → inner ℝ (S.Q i z) N ∈ Set.Ioo (L t) (H t)

def Planes (S : Sample R3 χ) (F : S.label → S.label → Prop) (m : ℕ) :=
  ∃ A : R3, ‖A‖ = 1 ∧ ∀ N : R3, ‖N‖ = 1 → ‖A-N‖ < 1/20 →
    ∃ L H : Fin m → ℝ, (∀ ⦃i j⦄, i < j → H i < L j) ∧ Across S F N L H

def station (r : Rows S f U l good F n) (e : Edge F) (i : Fin n) :=
  (S.L e.val.1).station (S.X (r i e).mark)

theorem planes (e : Edge F) {t : Fin m → Fin n}
    (p : Separated (station r e ∘ t) (fun j => scale (cells r (t j)))) :
    Planes S F m := by
  let A := S.L e.val.1
  let s := station r e ∘ t
  let d j := scale (cells r (t j))
  refine ⟨A.u,A.unit,?_⟩
  intro N unit v
  refine ⟨fun j => lo A N (s j) (d j),fun j => hi A N (s j) (d j),
    fun _ _ g => gap v (pos _) (pos _) (p g),?_⟩
  intro x y g j
  let a : Edge F := ⟨(x,y),g⟩
  refine ⟨_,(r (t j) a).data.hit,?_⟩
  intro z h
  exact between unit (pos _) (same_row r _ a e h)

end
end Voronoi.RowPlanes
