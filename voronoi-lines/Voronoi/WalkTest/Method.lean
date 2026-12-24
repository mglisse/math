import Voronoi.Extremes.Theorem

/-!
# Two ways to count a graph tested on several layers
-/

namespace Voronoi.WalkTest

open Finset Fast
open scoped Classical
noncomputable section

variable {α β ι : Type} {V : Bool → α → β} {E : Finset α} {D : ι → α → ℕ}
variable {W : Finset ι} {r k M : ℕ}

/-- Repeated compression has the smaller density bound. Using two
extreme continuations asks for fewer layers and shorter tests. -/
inductive Method
  | compression
  | extremes

def size (m : Method) := match m with
  | .compression => Pace.size
  | .extremes => Extremes.size

def layers (m : Method) := match m with
  | .compression => Pace.layers
  | .extremes => Extremes.layers

def cost (m : Method) := match m with
  | .compression => Pace.cost
  | .extremes => Extremes.cost

theorem fits (m : Method) (r : ℕ) : 2 ≤ size m r := by
  cases m with
  | compression => exact Pace.fits r
  | extremes => exact (by decide : 2 ≤ 3).trans (Nat.le_add_left _ _)

end
end Voronoi.WalkTest
