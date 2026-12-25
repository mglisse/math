import Voronoi.LocalTravel.Bound
import Voronoi.Tier.Final

/-!
# Quadratic failure counts and linear radii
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

theorem radius (u : Rate μ 0 f) : Rate μ 0 (fun h => LocalTravel.hops (f h)) := by
  simp only [LocalTravel.hops,AffineStars.zone,WalkCharts.radius_eq]
  have z := (((Rate.const 4).mul u).add (.const 19)).add (.const 2)
  exact z.add z

theorem layers (u : Rate μ 0 f) (p : Rate μ 0 g) :
    Rate μ 0 (fun h => LocalArms.layers (f h) (g h)) := by
  have x := (Rate.const 3).mul (((Rate.const 2).mul (u.add (.const 11))).add (.const 3))
  have y := (x.mul (x.mul ((Rate.const 4).add p))).add (.const 1)
  exact (y.add (.const StablePaint.layers)).add y

theorem stages (u : Rate μ 0 f) (p : Rate μ 0 g) :
    Rate μ 0 (fun h => SlidePrice.need (f h) (g h)) := by
  have a := layers (((Rate.const 11).mul u).add (.const 1)) (p.add p)
  exact ((Rate.const 2).mul ((Rate.const 4).mul ((Rate.const 2).mul a))).add (.const 1)

end
end Voronoi.TravelRate
