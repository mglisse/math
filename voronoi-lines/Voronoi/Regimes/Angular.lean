import Voronoi.Regimes.Scalar

/-!
# Angular comparisons from the same exclusion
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

theorem angular (g : Brace.Tools p) (x : Aperture.Excludes χ n) (z : Tier.Rate .height 0 p.angles.labels) :
    Covers p .stable := by
  obtain ⟨m,_,d⟩ := Brace.enough 1
  let h := max (Tripod.steps χ) (2*Ledge.length (Aperture.length n)+4)
  let B := max (Tripod.cost χ) (Aperture.price n (Joint.copies*Clip.cost)*2)
  exact stable (b:=h) (C:=B) z (Tripod.angular g.toTools d.toSpace (le_max_left ..) (le_max_left ..))
    (Ledge.angular_bound g d (Aperture.bound x _) (le_max_right ..) (le_max_right ..))

end
end Voronoi.Regimes
