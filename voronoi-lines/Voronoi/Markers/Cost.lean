import Voronoi.Markers.Column

/-!
# At most six groups for each long pair and cell
-/

namespace Voronoi.Markers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions ShortPairs Tables Beacons
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m h K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {r : ↥S.M → ℤ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
variable {g : Frame R3} {o o' : Bool}

namespace Column
variable (p : Column S a t A n b r x y z u g o o')
include p

theorem keys (h : Listed A U x z u) :
    (A.image (keyOf S x z u b)).card ≤ U.card*(3*2) := by
  have base : (A.image (record x z u)).card ≤ U.card := by
    refine card_le_card ?_
    intro e he
    obtain ⟨i,a,rfl⟩ := mem_image.mp he
    exact h i a
  refine Scopes.refine_count ?_ base
  intro m
  have d := Tables.few p.bands p.side p.placed m
  rw [Scopes.places_image] at d
  refine Scopes.refine_count (f:=b) ?_ ?_
  case refine_2 => convert d using 1; congr!
  intro q
  let V := (A.filter fun i => record x z u i = m).filter fun i => b i = q
  have sub : V ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
  have one (i) (hi : i ∈ V) : record x z u i = m ∧ b i = q :=
    ⟨(mem_filter.mp (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩
  have pay := card_le_univ (V.image fun i =>
    Beacons.low (ceiling (b i)) (S.d i.val) (u i).radius)
  rw [Fintype.card_bool] at pay
  refine (Scopes.transfer ?_).trans pay
  intro i hi j hj e
  exact Prod.ext ((one i hi).1.trans (one j hj).1.symm)
    (Prod.ext ((one i hi).2.trans (one j hj).2.symm) e)

end Column

end
end Voronoi.Markers
