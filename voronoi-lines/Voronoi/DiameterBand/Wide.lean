import Voronoi.DiameterBand.Normalized
import Voronoi.Travel.Count

/-!
# Any fixed ratio of diameters
-/

namespace Voronoi.DiameterBand

open Finset Exponent Exponent.Count Nearest Budget ContactOrder Tier Towers
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {f g : ℕ → ℕ} {b k d n h : ℕ} {R K D H : ℝ}

/-- Any fixed ratio, including the scale lost when a travel hypothesis
has only a constant overlap. -/
theorem wide (χ : Option ℕ) (p : 0 < K) :
    Guard.Bound (χ:=χ) (Travel.wide K) (Rate .height 1) := by
  refine BandCost.widen (samples χ) K ?_
  rintro S ⟨D,w⟩
  exact ⟨S.d,S.positive_d,fun _ m _ l => (w _ l).2.trans
    (mul_le_mul_of_nonneg_left (w _ m).1 p.le),fun _ _ h => h⟩

end
end Voronoi.DiameterBand
