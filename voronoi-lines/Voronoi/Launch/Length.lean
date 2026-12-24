import Voronoi.Launch.Setup

/-!
# Numbers of rows for the two path lengths
-/

namespace Voronoi.Launch

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
variable {s : ∀ h, Climb.Setup p (V h)}

theorem Controlled.short (a : Controlled s D) (v : Current.Profile .height V) :
    Tier.Rate .height 1 (fun h => (s h).shortRows) :=
  blocks v a.boxes.rise (wide v ((Rate.const 3).mul (rows v a.steps)))

theorem Controlled.long (a : Controlled s D) (v : Current.Profile .height V) :
    Tier.Rate .height 1 (fun h => (s h).longRows) :=
  blocks v a.boxes.rise (wide v ((rows v a.steps).mul (.const (68719476736+1))))

end
end Voronoi.Launch
