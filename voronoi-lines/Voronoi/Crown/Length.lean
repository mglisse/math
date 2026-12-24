import Voronoi.Current.Angles
import Voronoi.OneBand.Prices

/-!
# Lengths and costs in the contact test
-/

namespace Voronoi.Crown

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder Tier
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {b n k q L C h m D : ℕ} {R K ε s t d r δ η J : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {d₀ : ℕ} {f g x₀ y₀ : ℕ → ℕ} {V : ℕ → Short.Motion χ} {Z : Short.Angles χ}

theorem _root_.Voronoi.Tier.Rate.density (p : Rate μ n f) :
    Rate μ n (fun h => Orders.density (f h)) :=
  (Rate.const 2).mul (p.mul (.const _))

theorem length (a : Current.Profile μ V) (Z : Short.Angles χ) :
    Rate μ 0 (fun h => need (V h) Z) :=
  ((Rate.const 2).mul ((Rate.const _).add a.need)).add (.const 1)

theorem fee_bound (a : Current.Profile μ V) (z : Rate μ 0 Z.labels) (b : Rate μ 0 f) (L : ℕ) :
    Rate μ 2 (fun h => fee (V h) Z (f h) L h) :=
  (Rate.const L).mul ((b.exp 2).rise.mul (z.rise.rise.add (a.cap _))).density

end
end Voronoi.Crown
