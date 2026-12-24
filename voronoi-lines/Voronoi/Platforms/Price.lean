import Voronoi.Platforms.Rows

/-!
# Two colorings of the same observations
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

theorem loss (a : Tier.Rate .height 1 x) (t : Tier.Rate .height 2 (fun h => u h h)) :
    Tier.Rate .height 2 (fun h => Stations.loss (x h) (u h) h) :=
  (((count a).add (.const 1)).exp _).mul ((Rate.const 16).mul t)

theorem fee (a : Tier.Rate .height 1 x) (t : Tier.Rate .height 2 (fun h => u h h)) :
    Tier.Rate .height 2 (fun h => Stations.fee (x h) (u h) h) :=
  (cases a).mul ((a.rise.mul (.const 1)).add t)

theorem outer (a : Tier.Rate .height 1 x) (t : Tier.Rate .height 2 (fun h => u h h)) :
    Tier.Rate .height 2 (fun h => Stations.outer (x h) (u h) h) :=
  loss (u:=fun h => Stations.fee (x h) (u h)) (span a) (fee a t)

end
end Voronoi.Platforms
