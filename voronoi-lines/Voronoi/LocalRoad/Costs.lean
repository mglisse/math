import Voronoi.LocalRoad.Draw

/-!
# Polynomial length and single exponential price
-/

namespace Voronoi.LocalRoad

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel Synchrony Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f f₀ g₀ x y : ℕ → ℕ} {V : ℕ → Motion χ}
variable {p : Polar.Test R3 q χ} {g : Finset S.label → Finset S.label}
variable {z₀ : Finset S.label → R3} {b₁ N₀ : ℕ}

open Road

theorem rows_cost (P : Angles χ) (l : Rate .height 0 f) :
    Rate .height 0 (fun h => rows P (f h)) :=
  ((Rate.const 2).mul ((Rate.const _).add l)).add (.const 1)

theorem cost_bound (t : Rate .height 0 P.labels) (l : Rate .height 0 f) (s : Rate .height 1 g₀) :
    Rate .height 1 (fun h => cost P (f h) h (g₀ h)) :=
  (((rows_cost P l).exp 2).mul (t.rise.add s)).density

end
end Voronoi.LocalRoad
