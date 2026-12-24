import Voronoi.Tables.Count
import Voronoi.Powers.Place

/-!
# How to read one triple on each surviving path
-/

namespace Voronoi.Sheets

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {R : ↥S.M → ℝ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
open Tables
variable {H : S.label × S.label → Finset (Node f)} {p q : ↥S.M → Node f}
variable {L : ℕ} {Y : R3} {g : ℕ → ℕ}

def needed (S : Sample R3 χ) (p q : ↥S.M → Node f) (H : S.label × S.label → Finset (Node f)) :=
  univ.filter fun i : ↥S.M => ∀ e ∈ two i.val, Branches.Meets p q (H e) i

theorem mem_needed : i ∈ needed S p q H ↔ ∀ e ∈ two i.val, Branches.Meets p q (H e) i := by
  simp only [needed,mem_filter,mem_univ,true_and]

def archive (H : S.label × S.label → Finset (Node f)) :=
  univ.biUnion fun e : S.label × S.label =>
    ((H e).image fun t => (e,t)) ∪ ((H e).image fun t => (e.swap,t))

theorem archive_size (H : S.label × S.label → Finset (Node f)) :
    (archive (S:=S) H).card ≤ (∑ e, (H e).card)*2 := by
  rw [mul_two,← sum_add_distrib]
  exact card_biUnion_le.trans (sum_le_sum fun e _ =>
    (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))

theorem read (w : ∀ i, Tilted.Track S t i.val (p i) (q i))
    (h : ∀ i, S.Hit i.val (x i) (y i)) (H : S.label × S.label → Finset (Node f)) :
    ∃ s, Listed (needed S p q H) (archive (S:=S) H) x y s ∧ Placed S t (needed S p q H) s := by
  have one (i) : ∃ Z, i ∈ needed S p q H →
      ((x i,y i),Z) ∈ archive (S:=S) H ∧ p i ≤ Z ∧ Z ≤ q i := by
    by_cases g : i ∈ needed S p q H
    · rcases (h i).ne.lt_or_gt with l|l
      · obtain ⟨Z,d,v⟩ := mem_needed.mp g (x i,y i) (mem_two.mpr ⟨(h i).left,(h i).right,l⟩)
        exact ⟨Z,fun _ => ⟨mem_biUnion.mpr ⟨_,mem_univ _,mem_union_left _
          (mem_image_of_mem (fun t => ((x i,y i),t)) d)⟩,v⟩⟩
      obtain ⟨Z,d,v⟩ := mem_needed.mp g (y i,x i) (mem_two.mpr ⟨(h i).right,(h i).left,l⟩)
      exact ⟨Z,fun _ => ⟨mem_biUnion.mpr ⟨(y i,x i),mem_univ _,mem_union_right _
        (mem_image_of_mem (fun t => ((x i,y i),t)) d)⟩,v⟩⟩
    exact ⟨p i,fun e => (g e).elim⟩
  choose s a using one
  exact ⟨s,fun _ h => (a _ h).1,fun i h => (w i).localize (a i h).2.1 (a i h).2.2⟩

end
end Voronoi.Sheets
