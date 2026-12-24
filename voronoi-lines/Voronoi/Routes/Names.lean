import Voronoi.Routes.Length
import Voronoi.Gain.Repeated

/-!
# The cost of ordering visits by their names
-/

namespace Voronoi.Routes

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
variable {s : ℕ → Compass.Settings p}

theorem Controlled.names (a : Controlled s) : Tier.Rate .height 1 (fun h => Gain.rows (s h)) :=
  ((Rate.const _).mul ((Rate.const 10002).mul ((Rate.const 2).mul a.rows))).add (.const 1)

theorem Controlled.count (a : Controlled s) : Tier.Rate .height 1 (fun h => Gain.count (s h)) :=
  (strips a.boxes.rise a.names).add (.const 3)

theorem Controlled.charge (a : Controlled s) : Tier.Rate .height 2 (fun h => Gain.charge (s h) h) :=
  a.cost.mul ((Rate.const 2).mul (a.names.exp _))

end
end Voronoi.Routes
