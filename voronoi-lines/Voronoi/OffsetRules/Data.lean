import Voronoi.RowMarks.Rows

/-!
# The five angular comparison rules on the named edges
-/

namespace Voronoi.OffsetRules

open Finset OffsetOrder RowMarks
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {W : Finset (β × β)} {D : Ranges β} {P : β → ℝ}

/-- The order and all auxiliary heights may vary with the edges tested. -/
structure Rules (P : β → ℝ) (W : Finset (β × β)) where
  o : β → ℝ
  H : β → β → ℝ
  K : ℝ
  big : 1 ≤ K
  pos : ∀ ⦃x b⦄, (x,b) ∈ W → 0 ≤ H x b
  rows : ∀ ⦃x b y d⦄, (x,b) ∈ W → (y,d) ∈ W → x ≠ y → o x ≠ o y
  cols : ∀ ⦃x b y d⦄, (x,b) ∈ W → (y,d) ∈ W → b ≠ d → o b ≠ o d
  orient : ∀ ⦃x b⦄, (x,b) ∈ W → o x < o b
  base : ∀ ⦃x b⦄, (x,b) ∈ W → P x ≤ P b
  high : ∀ ⦃x b⦄, (x,b) ∈ W → P b ≤ H x b
  middle : ∀ ⦃x b y d i⦄, (x,b) ∈ W → (y,d) ∈ W → i = y ∨ i = d →
    o x < o i → o i < o b → P i ≤ K*H x b → H y d ≤ K*H x b
  apart : ∀ ⦃x b y d⦄, (x,b) ∈ W → (y,d) ∈ W → o x < o y → o y < o b → o b < o d →
    H x b ≤ K*H y d → H y d ≤ K*H x b → False
  jump : ∀ ⦃x b d⦄, (x,b) ∈ W → (x,d) ∈ W → o b < o d → K*H x d < P b
  exclude : ∀ ⦃x b d z y g⦄, (x,b) ∈ W → (x,d) ∈ W → (x,z) ∈ W → (y,g) ∈ W →
    P b < P d → P d < P z → P y ≤ P b → P z ≤ P g → o x < o y → False

/-- A packet at a retained edge within one test. -/
structure Offer (D : Ranges β) (S W : Finset (β × β)) (x b : β) : Prop where
  hit : (x,b) ∈ W
  low : ∃ c, (x,c) ∈ W ∧ D.p c = D.l x
  high : ∃ d, (x,d) ∈ W ∧ D.p d = D.r x
  left : ∃ i, (x,i) ∈ W ∧ D.l x < D.p i ∧ D.p i < D.p b
  right : ∃ i, (x,i) ∈ W ∧ D.p b < D.p i ∧ D.p i < D.r x ∧
    ∀ j, (x,j) ∈ S → D.p b < D.p j → D.p i < D.p j

end
end Voronoi.OffsetRules
