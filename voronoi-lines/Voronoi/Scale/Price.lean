import Voronoi.Scale.Size

/-!
# Paying for a variable number of annuli
-/

namespace Voronoi.Scale

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
attribute [local instance] Exposure.geometry
open Transverse ContactOrder Breadth Paths
variable {ε : ℝ} {D : ℕ}
open Precision ShortPairs Powers

theorem small (a : Tier.Rate .height 2 f) (b : Tier.Rate .height 2 g) (c : Tier.Rate .height 2 x)
    (D : ℕ) (p : Tier.Rate .height 1 y) :
    Tier.Rate .height 2 (fun h => Annular.price D (y h) h (f h) (g h) (x h) + 1) := by
  have v : Tier.Rate .height 2 (fun h => Guides.total D (y h) h (x h)) :=
    (Tier.price p .var).mul ((Tier.Rate.const 1).add (c.mul (.const _)))
  exact ((((a.add b).mul (v.add (.const (2*Markers.fee)))).mul
    (.const 2)).add (.const 1)).add (.const 1)

end
end Voronoi.Scale
