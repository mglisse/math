import Voronoi.Guides.Outside

/-!
# Charging visits to events at a label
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

variable {ι α : Type} [Fintype α] {T : Finset ℕ}
    {V : Finset ι} {name : ι → α} {atTime : ι → Finset ℕ}

def pay (V : Finset ι) (name : ι → α) (atTime : ι → Finset ℕ) (u : α) :=
  (V.filter fun j => name j = u).biUnion atTime

omit [Fintype α] in
theorem pay_sub {i : ι} (h : i ∈ V) : atTime i ⊆ pay V name atTime (name i) :=
  fun _ m => mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨h,rfl⟩,m⟩

omit [Fintype α] in
theorem valid (name : ι → α) (s : ∀ i, atTime i ⊆ T) :
    Timeline.Valid (pay V name atTime) T := by
  intro u q h
  obtain ⟨i,_,e⟩ := mem_biUnion.mp h
  exact s i e

theorem cost (name : ι → α) (s : ∀ i, (atTime i).card ≤ K) :
    Timeline.weight (pay V name atTime) ≤ V.card*K := by
  have one (u) : (pay V name atTime u).card ≤
      ∑ i ∈ V.filter (fun j => name j = u), K :=
    card_biUnion_le.trans (sum_le_sum fun i _ => s i)
  unfold Timeline.weight
  refine (sum_le_sum (s:=univ) (fun u _ => one u)).trans_eq ?_
  have e := sum_fiberwise V name (fun _ => K)
  rw [sum_const,smul_eq_mul] at e
  convert e using 1

theorem join {p q : α → Finset ℕ} (a : Timeline.Valid p T) (b : Timeline.Valid q T)
    (e : Timeline.weight p ≤ K) (l : Timeline.weight q ≤ D) :
    Timeline.Valid (fun z => p z ∪ q z) T ∧ Timeline.weight (fun z => p z ∪ q z) ≤ K+D := by
  refine ⟨fun z => union_subset (a z) (b z),?_⟩
  have w := sum_le_sum (s:=univ) (fun z _ => card_union_le (p z) (q z))
  rw [sum_add_distrib] at w
  exact w.trans (Nat.add_le_add e l)

end
end Voronoi.Guides
