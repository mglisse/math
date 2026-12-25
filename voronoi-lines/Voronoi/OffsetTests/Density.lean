import Voronoi.OffsetTests.Thinned
import Voronoi.Log.Sparsity

/-!
# A sparse cover of all edges passing the local tests
-/

namespace Voronoi.OffsetTests

open Finset OffsetOrder OffsetWalks OffsetRules RowMarks
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {W : Finset (β × β)} {D : Ranges β} {P : β → ℝ}

open Towers Log.Cut.Overlap

open Log Exponent.Count

variable [Fintype β]

theorem charged (many : 2*Fintype.card β ≤ tower r) (q : Tested P E (demand r)) :
    Charged E Prod.fst Prod.snd (2*expense r) := peel fun _ s => density many (q.below s)

theorem sparse [DecidableEq β] {F : β → β → Prop} {left : β → Prop} (d : ℕ)
    (many : 2*Fintype.card β ≤ tower r) (q : Tested P E (demand r))
    (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y) (sub : ∀ ⦃x y⦄, F x y → (x,y) ∈ E) :
    Sparse univ F d (2*expense r + 2*expense r) :=
  (charged many q).sparse lr fun x y g => ⟨(x,y),sub g,rfl,rfl⟩

end
end Voronoi.OffsetTests
