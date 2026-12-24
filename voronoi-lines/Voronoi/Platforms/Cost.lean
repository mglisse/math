import Voronoi.Platforms.Price

/-!
# Cost after measuring the whole path
-/

namespace Voronoi.Platforms

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Transverse
open Tier (Cost Rate)
attribute [local instance] Exposure.geometry
open Breadth Paths Stations
variable {ε : ℝ} {D : ℕ}

def price (V : Motion χ) (n : ℕ) (u : ℕ → ℕ) :=
  Breadth.price V (Stations.outer n u)

theorem cost (pv : Current.Profile .height V) (a : Tier.Rate .height 1 x) (t : Tier.Rate .height 2 (fun h => u h h)) :
    Tier.Rate .height 2 (fun h => price (V h) (x h) (u h) h) :=
  (pv.price _).add (pv.need.rise.rise.mul (outer a t))

end
end Voronoi.Platforms
