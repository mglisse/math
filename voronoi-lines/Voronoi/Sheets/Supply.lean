import Voronoi.Sheets.Paths

/-!
# Supplying the surviving triples and their proper subsets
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

open Branches

theorem pair {T : Finset S.label} (sz : T.card = 2)
    (d : ∀ e ∈ two T, Meets p q (H e) i) (R : Finset (Node f × Finset S.label)) :
    ∃ Z, (Z,T) ∈ book H R ∧ p i ≤ Z ∧ Z ≤ q i := by
  have one (x y) (l : x < y) (e : T = {x,y}) :
      ∃ Z, (Z,T) ∈ book H R ∧ p i ≤ Z ∧ Z ≤ q i := by
    subst T
    obtain ⟨Z,h,g⟩ := d (x,y) (mem_two.mpr ⟨mem_insert_self ..,by simp,l⟩)
    exact ⟨Z,mem_union_right _ (mem_biUnion.mpr ⟨(x,y),mem_univ _,mem_image_of_mem
      (fun z => (z,({x,y} : Finset S.label))) h⟩),g⟩
  obtain ⟨x,y,b,e⟩ := card_eq_two.mp sz
  rcases b.lt_or_gt with l|l
  · exact one x y l e
  exact one y x l (e.trans (pair_comm ..))

theorem supply (w : ∀ i, Tilted.Track S t i.val (p i) (q i))
    (sz : ∀ i : ↥S.M, i.val.card = 3)
    (cost : ∀ H, (needed S p q H).card ≤ (∑ e, (H e).card)*K) :
    Inner (fun i : ↥S.M => i.val) p q (K+1) := by
  intro H
  let R := (needed S p q H).image (fun i => (p i,i.val))
  refine ⟨book H R,?_,?_⟩
  · intro i T sub size h
    rcases size.eq_or_lt with l|l
    · exact pair l.symm h R
    have e := eq_of_subset_of_card_le sub (by rw [sz i]; omega)
    subst T
    exact ⟨p i,mem_union_left _ (mem_image_of_mem (fun j => (p j,j.val)) (mem_needed.mpr h)),
      le_rfl,(w i).scan.low⟩
  rw [mul_add,mul_one]
  exact (book_size H R).trans (Nat.add_le_add_right
    (card_image_le.trans (cost H)) _)

end
end Voronoi.Sheets
