import Voronoi.Pricing.Rank
import Voronoi.Recursive.Binary

/-!
# A binary tree of occupied cells for a list of times
-/

namespace Voronoi.Orchard

open Finset Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B : Finset ℕ}
open Repetition (row bits bits_large)
open Endpoint (Grid tier ref)

/-- The extra point M is allowed. -/
abbrev Point (M : ℕ) := Fin (M+1)
abbrev Chain (M : ℕ) := Endpoint.Tag Unit (Point M)

def grid (M : ℕ) : Grid (fun _ : Unit => fun x : Point M => x.val) where
  S := range (M+1)
  root := Recursive.binary _
  mem _ x := mem_range.mpr x.isLt
  distinct _ := Fin.val_injective
  clock _ := Equiv.refl _
  between _ i j l a b t e := by
    apply Recursive.cells.mpr
    refine le_antisymm (Nat.div_le_div_right (show i.val ≤ j.val from a)) ?_
    exact (Nat.div_le_div_right (show j.val ≤ l.val from b)).trans_eq (Recursive.cells.mp e).symm

def entries (M : ℕ) (A : Finset ℕ) (_ : Unit) : Finset (Point M) :=
  univ.filter (fun x => x.val ∈ A)

theorem entry {x : Point M} : x ∈ entries M A () ↔ x.val ∈ A := by simp [entries]

theorem mass (M : ℕ) (A : Finset ℕ) : Timeline.weight (entries M A) ≤ A.card := by
  simp only [Timeline.weight,Fintype.sum_unique]
  exact card_le_card_of_injOn Fin.val (fun _ m => entry.mp m) Fin.val_injective.injOn

theorem size (M : ℕ) : Fintype.card (Point M) ≤ 2^bits M := by
  rw [Fintype.card_fin]
  exact bits_large M

theorem center {x y : Point M} :
    (grid M).center () t x = (grid M).center () t y ↔
      x.val / 2^t = y.val / 2^t := Recursive.cells

theorem cell {x y : Point M} :
    (grid M).center () (t+1) x = (grid M).center () (t+1) y ↔
      row t x.val = row t y.val := center

theorem later (e : row i a = row i b) (l : i ≤ j) :
    row j a = row j b := same_block e (Nat.succ_le_succ l)

end
end Voronoi.Orchard
