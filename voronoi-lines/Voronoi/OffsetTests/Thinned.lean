import Voronoi.OffsetTests.Choose

/-!
# Restoring the discarded entries of the rows
-/

namespace Voronoi.OffsetTests

open Finset OffsetOrder OffsetWalks OffsetRules RowMarks
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {W : Finset (β × β)} {D : Ranges β} {P : β → ℝ}

open Towers Log.Cut.Overlap

def expense (r : ℕ) := 4 + 2*price r

theorem restore (s : S ⊆ E) (p : E.card ≤ 4*(E.image Prod.fst).card + 2*S.card)
    (a : Thin Prod.fst Prod.snd S (price r)) : Thin Prod.fst Prod.snd E (expense r) := by
  let M := mass E Prod.fst Prod.snd
  have t := a.trans (Nat.mul_le_mul_left _ (mass_mono _ _ s))
  have b : (E.image Prod.fst).card ≤ M := Nat.le_add_right ..
  unfold Thin expense
  rw [add_mul,mul_assoc]
  exact p.trans (Nat.add_le_add (Nat.mul_le_mul_left _ b) (Nat.mul_le_mul_left _ t))

theorem density [Fintype β] (many : 2*Fintype.card β ≤ tower r)
    (q : Tested P E (demand r)) : Thin Prod.fst Prod.snd E (expense r) := by
  obtain ⟨_,_,_,s,b,p⟩ := thin q
  exact restore s b (OffsetWalks.density many p)

end
end Voronoi.OffsetTests
