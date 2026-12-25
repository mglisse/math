import Voronoi.Orchard.Branch

/-!
# The cost of recording the branching heights
-/

namespace Voronoi.Orchard

open Finset Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B : Finset ℕ}
open Repetition (row bits bits_large)
open Endpoint (Grid tier ref)

theorem ordinary_total (M : ℕ) (A : Finset ℕ) :
    ∑ v : Chain M, (ordinary A v).card ≤ 2*A.card :=
  le_trans (sum_le_sum (fun _ _ => card_image_le)) (((grid M).branches_cost (entries M A)).trans
    (Nat.mul_le_mul_left _ (mass _ _)))

theorem lower_tower (b : M ≤ Towers.tower (r+1)+1) : bits M ≤ Towers.tower r + 1 := by
  rw [Towers.rise] at b
  have x : 1 < 2 ^ Towers.tower r := Nat.one_lt_two_pow (Towers.pos r).ne'
  exact Ledger.enough (by rw [pow_succ]; omega) (by omega)

def price (r : ℕ) := Pricing.scale (r+1)^(r+1) + r

theorem bill (h : bits M ≤ Towers.tower r + 1) :
    Recursive.bill (r+1) r (bits M + 1) ≤ price r := by
  refine Pricing.rank_bill ?_
  have a : 3 ≤ Pricing.scale (r+1) := by
    unfold Pricing.scale
    exact (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left (by omega) _)
  exact le_trans (b := 3 * Towers.tower r) (by have := Towers.pos r; omega)
    (Nat.mul_le_mul_right _ a)

end
end Voronoi.Orchard
