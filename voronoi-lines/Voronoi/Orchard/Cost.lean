import Voronoi.Orchard.Sheets

/-!
# The list size grows additively after a constant factor
-/

namespace Voronoi.Orchard

open Finset Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B : Finset ℕ}
open Repetition (row bits bits_large)
open Endpoint (Grid tier ref)

def Small (F : Rule) (d : ℕ) := ∀ A, (F A).card ≤ d*A.card

def toll (r : ℕ) := 4^r * 3

theorem charge (h : M ≤ Towers.tower r + 1) (A : Finset ℕ) :
    (Agreement.cuts r M A).card ≤ toll r * A.card^(r+1) := by
  rcases A.eq_empty_or_nonempty with rfl|e
  · cases r <;> simp [Agreement.cuts]
  have z : Agreement.cost r M ≤ toll r :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (CompactCuts.short h))
  have a : A.card^r ≤ A.card^(r+1) := Nat.pow_le_pow_right (card_pos.mpr e) (by omega)
  exact (CompactCuts.price ..).trans ((Nat.mul_le_mul a z).trans_eq (mul_comm ..))

def invoice (r d : ℕ) := 1 + 6*(d + toll r * price r)

theorem subtotal {F : Rule} (z : Small F d) (h : bits M ≤ Towers.tower r+1) (A : Finset ℕ) :
    ∑ v : Chain M, (queries r F A v).card ≤ d*(2*A.card) + toll r*(2*A.card*price r) := by
  apply le_trans _ (Nat.add_le_add (Nat.mul_le_mul_left d (ordinary_total M A))
    (Nat.mul_le_mul_left (toll r) (changes_total h A)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ _ => (card_union_le ..).trans (Nat.add_le_add (z _) (charge h _))

theorem make_small {F : Rule} (z : Small F d) (h : bits M ≤ Towers.tower r+1) :
    Small (make r M F) (invoice r d) := by
  intro A
  refine (card_union_le ..).trans (le_trans (Nat.add_le_add_left (card_biUnion_le.trans
    (sum_le_sum fun _ _ => post_size ..)) _) ?_)
  rw [← sum_mul]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ (subtotal z h A)) _).trans_eq ?_
  unfold invoice
  ring

end
end Voronoi.Orchard
