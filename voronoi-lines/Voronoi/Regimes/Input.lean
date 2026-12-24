import Voronoi.Regimes.Tasks
import Voronoi.Latch.Finish

/-!
# The principal input estimate assuming the short-chord count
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

theorem input (g : Brace.Tools p) (z : Tier.Rate .height 0 p.angles.labels)
    (w : Guard.Bound (χ:=χ) (Soft.Eligible Batch.margin) (Tier.Rate .height 2)) :
    Guard.Bound (χ:=χ) (Needle.Input p.c p.J p.cut (10^40) 101) (Tier.Rate .height 2) := by
  obtain ⟨V,a⟩ := Current.motion_for .height χ
  have x : Aperture.Excludes χ (Wing.steps χ + 3) := Wing.sufficient (Latch.last χ)
  obtain ⟨l,m⟩ := scalar g x
  exact Charges.input a z (tasks l m (angular g x z) w)

end
end Voronoi.Regimes
