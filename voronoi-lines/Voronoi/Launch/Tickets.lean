import Voronoi.Launch.Price

/-!
# Tickets for paths of both lengths
-/

namespace Voronoi.Launch

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
variable {s : ∀ h, Climb.Setup p (V h)}

theorem Controlled.tickets (a : Controlled s D) (v : Current.Profile .height V) (F : ℕ) :
    Tier.Rate .height 2 (fun h => Double.ticket (s h).shortRows F h ((s h).price h)
      + Double.ticket (s h).longRows F h ((s h).other h)) :=
  (Rates.ticket (a.short v) F (a.price v)).add (Rates.ticket (a.long v) F (a.other v))

end
end Voronoi.Launch
