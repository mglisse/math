import Voronoi.Routes.Slide
import Voronoi.Ramp.Launch

/-!
# Counting the angle tests in one block
-/

namespace Voronoi.Launch

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}

theorem many (t : Tier.Rate .height 1 x) : Tier.Rate .height 1 (fun h => Powers.many (x h)) :=
  (Rate.const _).mul (t.mul (.const 9))

theorem trials (t : Tier.Rate .height 1 x) : Tier.Rate .height 1 (fun h => Powers.trials (x h)) :=
  (Rate.const _).mul (((Rate.const 2).mul (many t)).add (.const 1))

theorem rows (a : Current.Profile .height V) (t : Tier.Rate .height 1 x) :
    Tier.Rate .height 1 (fun h => Powers.rows (V h) (x h)) :=
  (a.need.rise.mul (((((trials t).add (.const 1)).add (.const 2)).add (.const 1)).add (.const 1))).add
    (.const 1)

end
end Voronoi.Launch
