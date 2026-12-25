import Voronoi.Fast.Advance

/-!
# Permanent intervals and local angular orders
-/

namespace Voronoi.OffsetOrder

open Finset Fast
open scoped Classical
noncomputable section


variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}

/-- Only the column offset and the two ends of the interval are shared between tests. -/
structure Ranges (β : Type) where
  p : β → ℝ
  l : β → ℝ
  r : β → ℝ

variable {D : Ranges β}

def Within (D : Ranges β) (x b : β) := D.l x ≤ D.p b ∧ D.p b ≤ D.r x

def Smaller (D : Ranges β) (x y : β) := D.l y < D.l x ∧ D.r x < D.r y

def Below (D : Ranges β) (x y : β) := x = y ∨ Smaller D x y

/-- All other quantities can be chosen anew on each test. -/
structure Chart (D : Ranges β) (T : Finset (β × β)) where
  o : β → ℝ
  H : β → β → ℝ
  K : ℝ
  big : 1 ≤ K
  pos : ∀ ⦃x b⦄, (x,b) ∈ T → 0 ≤ H x b
  rows : ∀ ⦃x b y d⦄, (x,b) ∈ T → (y,d) ∈ T → x ≠ y → o x ≠ o y
  cols : ∀ ⦃x b y d⦄, (x,b) ∈ T → (y,d) ∈ T → b ≠ d → o b ≠ o d
  orient : ∀ ⦃x b⦄, (x,b) ∈ T → o x < o b
  early : ∀ ⦃x b d⦄, (x,b) ∈ T → (x,d) ∈ T → o b < o d → D.p d < D.p b
  inside : ∀ ⦃x b⦄, (x,b) ∈ T → Within D x b
  high : ∀ ⦃x b⦄, (x,b) ∈ T → D.p b ≤ H x b
  room : ∀ ⦃x b⦄, (x,b) ∈ T → K*(K*H x b) < D.r x
  top : ∀ ⦃x b y d⦄, (x,b) ∈ T → (y,d) ∈ T → o x < o y → o y < o b →
    D.p d ≤ D.p b → D.r y ≤ K*H x b
  middle : ∀ ⦃x b y d⦄, (x,b) ∈ T → (y,d) ∈ T → o x < o d → o d < o b →
    D.p d ≤ K*H x b → H y d ≤ K*H x b
  crossing : ∀ ⦃x b y d⦄, (x,b) ∈ T → (y,d) ∈ T → o x < o y → o y < o b → o b < o d →
    D.p d ≤ D.p b → D.p b ≤ K*H y d → False
  nest : ∀ ⦃x b y d⦄, (x,b) ∈ T → (y,d) ∈ T → o x < o y → Within D y b →
    Smaller D y x
  one : ∀ ⦃x b d y z⦄, (x,b) ∈ T → (x,d) ∈ T → (y,z) ∈ T → o x < o y →
    Within D y b → Within D y d → b = d

def Tests (D : Ranges β) (S : Finset (β × β)) :=
  ∀ T ⊆ S, T.card ≤ 6 → Nonempty (Chart D T)

def ends : Bool → β × β → β
  | false, e => e.1
  | true, e => e.2

def Increasing (D : Ranges β) (e f : β × β) :=
  D.r e.1 < D.r f.1 ∨ D.p f.2 < D.p e.2

end
end Voronoi.OffsetOrder
