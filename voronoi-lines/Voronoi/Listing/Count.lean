import Voronoi.Listing.Test
import Voronoi.Runs.Lift
import Voronoi.Repetition.Growth

/-!
# Forest repetitions follow directly from the ordered estimate
-/

namespace Voronoi.Listing

open Finset Heavy Timeline Repetition
open scoped Classical
noncomputable section

variable {α γ κ : Type} [Fintype α] [Fintype γ] [PartialOrder γ]
variable {v w s t : γ} {A : Finset γ} {x y : α} {e : α × α}
variable {E : γ → Finset (α × α)} {V : γ → Finset α}
variable {U : Finset κ} {p : κ → α × α} {L : κ → Finset γ}
variable {b h D : ℕ} {f : γ → ℕ}

variable {m X Y : ℕ}

/-- One more interval in the ordered problem suffices for arbitrary
forests. The events may lie strictly between visits to the edge. -/
theorem transfer (est : Estimate (b+1) m X Y) (q : 0 < b) (τ : Forest γ)
    (size : Fintype.card γ ≤ m) (g : Test E b D) (k : Spaced E V)
    (r : Cover E U p L) :
    ∑ v, (E v).card ≤ X * U.card + Y * D * ∑ v, (V v).card := by
  obtain ⟨f,o⟩ := listing τ univ
  have n : (univ.image f).card ≤ m := card_image_le.trans (card_univ.trans_le size)
  have w : Inside (names E) (steps E f) (univ.image f) :=
    fun _ _ => image_mono f (filter_subset _ _)
  have t : Valid (events V f) (univ.image f) := fun _ => image_mono f (filter_subset _ _)
  have z := Runs.from_ordinary est n w t (charges o τ k)
    (Runs.erase (disjoint o) (by omega : 2 ≤ b+1) (fun _ _ => order_test o g))
  rw [total o] at z
  exact (mass_bound o E).trans (z.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (names_bound r)) _))

theorem count (q : 0 < b) (τ : Forest γ) (size : Fintype.card γ ≤ 2^h)
    (g : Test E b D) (k : Spaced E V) (r : Cover E U p L) :
    ∑ v, (E v).card ≤ Short.price (b+1) h * (U.card + D * ∑ v, (V v).card) := by
  rw [mul_add,← mul_assoc]
  exact transfer (Short.valid _ _) q τ size g k r

theorem at_nodes (q : 0 < b) (τ : Forest γ) (size : Fintype.card γ ≤ 2^h)
    (g : Test E b D) (k : Ends E V) (r : Cover E U p L) :
    ∑ v, (E v).card ≤ Short.price (b+1) h * (U.card + D * ∑ v, (V v).card) :=
  count q τ size g (spaced_of_ends k) r

theorem power (b : ℕ) : ∃ k : ℕ, ∀ h, Short.price (b+1) h ≤ (Nat.log 2 h + 2)^k :=
  (Small.price _).bound

end
end Voronoi.Listing
