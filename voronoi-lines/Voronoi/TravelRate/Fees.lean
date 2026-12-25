import Voronoi.TravelRate.Stars
import Voronoi.Orders.Density

/-!
# Costs as functions of the logarithmic size bound
-/

namespace Voronoi.TravelRate

open Finset Exponent Exponent.Count Nearest Travel Synchrony LocalTravel Tier Towers
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m k l h J q : ℕ} {E : Finset (S.label × S.label)}
variable {r r' : Fin (S.k+2)} {σ : Bool → Bool}
variable {R : Ribbon.Rows S F n} {D : Fin n → Edges F → ℝ}
variable {f g : ℕ → ℕ} {μ : Basis}

theorem rounds (μ : Basis) : Rate μ 0 LocalTravel.rounds :=
  (Tier.height μ).add (.const 3)

theorem rows (μ : Basis) (χ : Option ℕ) (m : ℕ) :
    Rate μ 0 (LocalTravel.count χ m) :=
  stages (rounds μ) (.const (SlicePlans.loss (χ.getD 0) m))

theorem length (μ : Basis) (χ : Option ℕ) (m : ℕ) :
    Rate μ 0 (LocalTravel.need χ m) := by
  have t := radius (((Rate.const 11).mul (rounds μ)).add (.const 1))
  exact ((rows μ χ m).mul ((Rate.const 2).mul (t.add (.const 1)))).add (.const 1)

theorem bill (μ : Basis) (χ : Option ℕ) (m : ℕ) :
    Rate μ 1 (LocalTravel.cost χ m) :=
  fee (rows μ χ m) (rounds μ)

theorem density (μ : Basis) (χ : Option ℕ) (m : ℕ) :
    Rate μ 1 (fun h => Orders.density (LocalTravel.cost χ m h)) :=
  (Rate.const 2).mul ((bill μ χ m).mul (.const _))

end
end Voronoi.TravelRate
