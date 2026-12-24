import Voronoi.Launch.Rows

/-!
# The price of the angle and motion tests
-/

namespace Voronoi.Launch

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}

theorem rate (t : Tier.Rate .height 1 x) (q : Tier.Rate .height 2 (fun h => u h h)) :
    Tier.Rate .height 2 (fun h => Powers.rate (x h) (u h) h) :=
  (((many t).add (.const 1)).exp _).mul ((t.rise.mul (.const 1)).add q)

theorem fee (t : Tier.Rate .height 1 x) (q : Tier.Rate .height 2 (fun h => u h h)) :
    Tier.Rate .height 2 (fun h => Powers.fee (x h) (u h) h) :=
  (((trials t).add (.const 1)).exp _).mul ((Rate.const 16).mul (rate t q))

theorem cost (a : Current.Profile .height V) (t : Tier.Rate .height 1 x) (q : Tier.Rate .height 2 (fun h => u h h)) :
    Tier.Rate .height 2 (fun h => Powers.cost (V h) (x h) (u h) h) :=
  (a.price _).density.add ((fee t q).density.mul ((Rate.const 2).mul a.need.rise.rise))

end
end Voronoi.Launch
