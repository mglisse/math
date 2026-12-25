import Voronoi.OffsetTests.Density

/-!
# An explicit bound under the five rules of the local angular test
-/

namespace Voronoi.OffsetTests

open Finset OffsetOrder OffsetWalks OffsetRules RowMarks
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {W : Finset (β × β)} {D : Ranges β} {P : β → ℝ}

open Towers Log.Cut.Overlap

/-- The order on any thirty edges of a short neighborhood can be chosen
independently. The offsets are the same in all tests. -/
theorem graph [Fintype β] {side : β → Prop} (bip : ∀ e ∈ E, side e.1 ∧ ¬side e.2)
    (test : Tested P E (11*(logStar (Fintype.card β)+2)+1)) :
    E.card ≤ 2^((logStar (Fintype.card β)+3)*916+3) * Fintype.card β := by
  let r := logStar (Fintype.card β)+2
  have t := mass_bound (U:=univ) (fun _ _ => ⟨mem_univ _,mem_univ _⟩) bip
  rw [card_univ] at t
  refine (density (sufficient _) test).trans (Nat.mul_le_mul ?_ t)
  change 4 + 2 * 2^((r+1)*916) ≤ 2^((r+1)*916+3)
  have p : 0 < (2:ℕ)^((r+1)*916) := by positivity
  rw [pow_add]
  omega

end
end Voronoi.OffsetTests
