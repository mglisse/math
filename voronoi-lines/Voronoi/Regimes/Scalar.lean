import Voronoi.Regimes.Stable
import Voronoi.Aperture.Tests

/-!
# Scalar comparisons from the four-edge exclusion
-/

namespace Voronoi.Regimes

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u v : ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
open Tier
variable {C H L : ℕ}
open Charges

theorem scalar (g : Brace.Tools p) (x : Aperture.Excludes χ n) :
    Covers p .low ∧ Covers p .middle := by
  let h := max (Hinge.length χ) (Hinge.steps (Ledge.length (Aperture.length n)))
  let B := max (Hinge.rate χ) (Hinge.cost Hinge.boxesCount (Aperture.price n Joint.copies))
  exact slabs (b:=h) (C:=B) (Hinge.scalar g.toTools (le_max_left ..) (le_max_left ..))
    (Ledge.scalar_bound g (Aperture.bound x _) (le_max_right ..) (le_max_right ..) 1)

end
end Voronoi.Regimes
