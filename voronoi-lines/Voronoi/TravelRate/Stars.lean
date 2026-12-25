import Voronoi.TravelRate.Layers

/-!
# The star orders cost one exponential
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

theorem price (u : Rate μ 0 f) (p : Rate μ 0 g) :
    Rate μ 1 (fun h => SlidePrice.price (f h) (g h)) := by
  have x := u.exp 2
  have y := (((p.add (.const 1)).mul (.const 916)).add (.const 469)).exp 2
  have z := (Rate.const WalkFees.factor).mul (x.mul y)
  have w := (Rate.const 4).mul ((x.mul x).mul z)
  have n := ((Rate.const 2).mul u).add (.const 1)
  exact x.mul ((Rate.const 2).mul (w.power n))

theorem fee (u : Rate μ 0 f) (p : Rate μ 0 g) :
    Rate μ 1 (fun h => LocalPlanes.fee (f h) (g h)) := by
  have t := (Rate.const 2).mul (price u p)
  exact t.add t

end
end Voronoi.TravelRate
