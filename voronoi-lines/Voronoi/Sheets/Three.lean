import Voronoi.Sheets.Inner

/-!
# The three pairs of a marked triple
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

def sorted {α : Type} [LinearOrder α] (e : α × α) := (min e.1 e.2,max e.1 e.2)

theorem endpoints {α : Type} [LinearOrder α] {x y z : α} (e : α × α)
    (h : e ∈ two ({x,y,z} : Finset α)) :
    sorted (x,y) = e ∨ sorted (x,z) = e ∨ sorted (y,z) = e := by
  obtain ⟨u,v⟩ := e
  obtain ⟨l,r,g⟩ := mem_two.mp h
  simp only [mem_insert,mem_singleton] at l r
  change u < v at g
  simp only [sorted,Prod.mk.injEq]
  rcases l with rfl|rfl|rfl <;> rcases r with rfl|rfl|rfl <;>
    simp_all [min_eq_left g.le,max_eq_right g.le,min_eq_right g.le,max_eq_left g.le]

def marks (A : Finset ↥S.M) := A.image (fun i => i.val)

theorem marks_size (A : Finset ↥S.M) : (marks A).card = A.card :=
  card_image_of_injective _ Subtype.val_injective

theorem marks_sub (A : Finset ↥S.M) : marks A ⊆ S.M := by
  intro i h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact j.property

variable (d : Page S a t n b x y z)
include d

theorem labels (i : ↥S.M) : i.val = {x i,y i,z i} := by
  have p := d.first.both _ (mem_univ i)
  have q := d.second.both _ (mem_univ i)
  refine (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨p.hit.left,insert_subset_iff.mpr
    ⟨p.hit.right,singleton_subset_iff.mpr p.long.hit.right⟩⟩) ?_).symm
  rw [d.routes.size3 i.property]
  simp [p.hit.ne,p.long.hit.ne,q.long.hit.ne]

theorem pairs (A : Finset ↥S.M) :
    (Count.support (marks A)).card ≤
      (A.image (edge x y)).card + ((A.image (edge x z)).card + (A.image (edge y z)).card) := by
  let W := (A.image (edge x y)) ∪ ((A.image (edge x z)) ∪ (A.image (edge y z)))
  have sub : Count.support (marks A) ⊆ W.image sorted := by
    intro e h
    obtain ⟨T,g,u⟩ := mem_biUnion.mp h
    obtain ⟨i,a,rfl⟩ := mem_image.mp g
    rw [labels d] at u
    rcases endpoints e u with l|l|l
    · exact mem_image.mpr ⟨_,mem_union_left _ (mem_image_of_mem (edge x y) a),l⟩
    · exact mem_image.mpr ⟨_,mem_union_right _ (mem_union_left _ (mem_image_of_mem (edge x z) a)),l⟩
    exact mem_image.mpr ⟨_,mem_union_right _ (mem_union_right _ (mem_image_of_mem (edge y z) a)),l⟩
  exact (card_le_card sub).trans (card_image_le.trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_union_le ..) _)))

end
end Voronoi.Sheets
