import Voronoi.WalkTest.Method

/-!
# The two methods accept the same comparisons
-/

namespace Voronoi.WalkTest

open Finset Fast
open scoped Classical
noncomputable section

variable {α β ι : Type} {V : Bool → α → β} {E : Finset α} {D : ι → α → ℕ}
variable {W : Finset ι} {r k M : ℕ}

theorem count [Fintype ι] {m : Method}
    (p : Safe V E W D (size m r) k (Pace.length r) M)
    (many : layers m k r < W.card) :
    Compression.ThinAt V E (cost m (Fintype.card ι) r M) := by
  cases m with
  | compression => exact Pace.count p many
  | extremes => exact Extremes.count p many

/-- Either method is sufficient at any fixed logarithmic depth. -/
theorem at_power (m : Method) (b r : ℕ) :
    Agreement.Bound r (fun h => cost m b (r+1) (2^h)) := by
  cases m with
  | compression => exact Pace.at_power b r
  | extremes => exact Extremes.at_power b r

end
end Voronoi.WalkTest
