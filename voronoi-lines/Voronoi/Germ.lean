import Voronoi.Germ.Transfer
import Voronoi.Germ.Cost
import Voronoi.Incidence.Affine

/-!
# Transfer of incidence bounds from generic diagrams and tested weak quartets
-/

namespace Voronoi.Germ

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology ContDiff
noncomputable section

theorem increase {α : Type} {L : α → Site R3} {G H : ℕ}
    (generic : NearCost L G) (l : G ≤ H) : NearCost L H := by
  intro ι _ e R
  filter_upwards [generic e R] with B v p g
  have b := v p g
  have h := Nat.mul_le_mul_right (Fintype.card ι ^ 2) l
  exact ⟨fun M z => (b.three M z).trans h,b.four.trans h⟩

/-- It suffices to control the tested records on subfamilies
of this input and the generic counts in bounded regions near it. -/
theorem local_transfer :
    ∃ K : ℕ, 0 < K ∧
    ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    ∀ F : ↥L → Site R3, (∀ i : L, Set.range (F i).atStation = (i.val : Set R3)) →
    ∀ G : ℕ, 1 ≤ G → NearCost F G → Records F G →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      (lineDiagram L).ncard + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        K * (G*L.card^2) := by
  obtain ⟨d,pos,use⟩ := fixed_allowance
  obtain ⟨k,h⟩ := Fan.local_reduction
  have t : 0 < total k := by unfold total; omega
  have z : 1 ≤ 256*limit := Nat.mul_pos (by decide) limit_pos
  refine ⟨(d^13 + d^14 + d^24)*total k*(256*limit),by positivity,?_⟩
  intro L ne F g G one generic records
  have a : 1 ≤ Fintype.card ↥L := by simpa using Finset.card_pos.mpr ne
  haveI : Nonempty ↥L := Fintype.card_pos_iff.mp a
  let D := 256*limit*G
  have c : Allowance F d D := use (Nat.mul_pos z one)
    (increase generic (Nat.le_mul_of_pos_left _ z))
  have r : ListCost F D := records.lists
  obtain ⟨u,v,w,b⟩ := Lines.combined_with g c (cover h c a r (Lines.distinct g))
  rw [Fintype.card_coe] at b
  exact ⟨u,v,w,b.trans_eq (by unfold D; ring)⟩

/-- If the generic feature count and the number of tested weak quartets
both have allowance `G r²` for all input sizes `r ≤ n`, then so does the
combined count for arbitrary lines, up to an absolute factor.

The second assumption concerns only different sets of four nearest
labels, with at most one appearance of a pair per point and with bounded
exceptions to exposure on every two-color test. -/
theorem transfer :
    ∃ K : ℕ, 0 < K ∧
    ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ G : ℕ, 1 ≤ G → GenericCost L.card G → TestCost L.card G →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      (lineDiagram L).ncard + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        K * (G*L.card^2) := by
  obtain ⟨K,p,h⟩ := local_transfer
  refine ⟨K,p,?_⟩
  intro L ne m G one generic records
  choose F g using fun i : L => Lines.realization (m i.val i.property)
  refine h L ne F g G one (GenericCost.near ?_ F) (TestCost.records ?_ F) <;>
    rwa [Fintype.card_coe]

end
end Voronoi.Germ
