import Voronoi.TravelBands.Groups

/-!
# Only four observations are spent before the moving-pairs test
-/

namespace Voronoi.TravelBands

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed Synchrony OffsetWalks Opposed
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h : ℕ} {T A : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {i j : Fin n} {R : Ribbon.Rows S F n}
variable {B : ℕ} {k : Edges F} {V : Motion χ} {s : Fin b → Fin n}
variable {L H : Fin b → ℝ}

theorem test (V : Motion χ) (pack : Spatial.Packing (R3 × ℝ) 201000000 B)
    (p : Board S T U σ F R) (many : b+4 ≤ n) (m : V.need ≤ b) :
    Sparse univ F q (fee V B b (levels S.n)) := by
  let i : Fin n := ⟨1,by omega⟩
  let j : Fin n := ⟨3,by omega⟩
  let z (t : Fin b) : Fin n := ⟨t.val+4,by omega⟩
  refine groups V pack p (s:=z) (i:=i) (j:=j) (by change 0 < 1; decide) le_rfl ?_ ?_ m
  · intro t
    exact Fin.lt_def.mpr (by dsimp [z,j]; omega)
  intro x y g
  exact Fin.lt_def.mpr (Nat.add_lt_add_right g 4)

theorem sparse (V : Motion χ) (pack : Spatial.Packing (R3 × ℝ) 201000000 B)
    (p : Board S T U σ F R) (many : V.need+4 ≤ n) :
    Sparse univ F q (fee V B V.need (levels S.n)) :=
  test V pack p many le_rfl

end
end Voronoi.TravelBands
