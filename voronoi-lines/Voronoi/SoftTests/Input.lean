import Voronoi.SoftTests.Count
import Voronoi.Regimes.Input

/-!
# Discharging the short-chord hypothesis
-/

namespace Voronoi.SoftTests

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier (Cost Rate)
attribute [local instance] Exposure.geometry
open Breadth Paths Copies ShortPairs Soft
variable {r κ : ℝ}

theorem input {p : Plot.Parameters χ} (g : Brace.Tools p) (z : Tier.Rate .height 0 p.angles.labels) :
    Guard.Bound (χ:=χ) (Needle.Input p.c p.J p.cut (10^40) 101) (Tier.Rate .height 2) :=
  Regimes.input g z (count (by norm_num [Batch.margin]))

end
end Voronoi.SoftTests
