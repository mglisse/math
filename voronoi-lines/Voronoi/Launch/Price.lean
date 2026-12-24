import Voronoi.Launch.Length

/-!
# Prices for the two path lengths
-/

namespace Voronoi.Launch

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
variable {s : ∀ h, Climb.Setup p (V h)}

theorem Controlled.price (a : Controlled s D) (v : Current.Profile .height V) :
    Tier.Rate .height 2 (fun h => (s h).price h) :=
  (Rate.const 2).mul (early v (combined v ((Rate.const 3).mul (rows v a.steps))
    (cost v a.steps a.fee)))

theorem Controlled.other (a : Controlled s D) (v : Current.Profile .height V) :
    Tier.Rate .height 2 (fun h => (s h).other h) :=
  (Rate.const 2).mul (early v (combined v ((rows v a.steps).mul (.const (68719476736+1)))
    (cost v a.steps a.fee)))

end
end Voronoi.Launch
