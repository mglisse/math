import Voronoi.OffsetWalks.Near
import Voronoi.Exponent.Blocks

/-!
# Ranking the endpoints with equal values kept together
-/

namespace Voronoi.OffsetWalks

open Finset OffsetOrder Fast
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {D : Ranges β}

variable [Fintype β]

open Exponent.Ordered

def number (P : β → ℝ) (x : β) := rank (univ.image P) (P x)

theorem number_lt (P : β → ℝ) (x : β) : number P x < Fintype.card β :=
  (rank_lt (mem_image_of_mem P (mem_univ x))).trans_le
    (card_image_le.trans (card_univ.le))

theorem number_strict (P : β → ℝ) : number P x < number P y ↔ P x < P y :=
  rank_order (mem_image_of_mem _ (mem_univ _)) (mem_image_of_mem _ (mem_univ _))

theorem number_weak (P : β → ℝ) : number P x ≤ number P y ↔ P x ≤ P y :=
  by rw [← not_lt,number_strict,not_lt]

theorem number_eq (P : β → ℝ) : number P x = number P y ↔ P x = P y := by
  rw [le_antisymm_iff,number_weak,number_weak,le_antisymm_iff]

def color (D : Ranges β) (e : β × β) :=
  number D.r e.1 + number (fun b => -D.p b) e.2

theorem bounded (D : Ranges β) (e : β × β) : color D e ≤ 2 * Fintype.card β := by
  rw [two_mul]
  exact Nat.add_le_add (number_lt ..).le (number_lt ..).le

theorem rise (p : ascend (color D) e f) : Increasing D e f := by
  by_contra! h
  have a : D.r f.1 ≤ D.r e.1 := not_lt.mp (fun v => h (.inl v))
  have b : D.p e.2 ≤ D.p f.2 := not_lt.mp (fun v => h (.inr v))
  exact p.not_ge (Nat.add_le_add ((number_weak _).mpr a)
    ((number_weak (fun z => -D.p z)).mpr (neg_le_neg b)))

end
end Voronoi.OffsetWalks
