import Voronoi.Routes.Settings
import Voronoi.Compass.Charge

/-!
# The spatial return test on the short pair
-/

namespace Voronoi.Routes

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
variable {s : ℕ → Compass.Settings p}

theorem strips {μ : Basis} (d : Rate μ 1 f) (b : Rate μ 1 g) :
    Rate μ 1 (fun h => Strips.steps (f h) (g h)) :=
  (b.add (.const 1)).mul (((Rate.const 4).mul d).add (.const 1))

theorem Controlled.length (a : Controlled s) : Tier.Rate .height 1 (fun h => (s h).length) := by
  have t := ((Rate.const 3).mul ((Rate.const 2).mul a.rows)).add (.const 1)
  exact (strips a.boxes.rise t).add (.const 3)

theorem Controlled.cost (a : Controlled s) : Tier.Rate .height 2 (fun h => (s h).cost h) :=
  a.fee.density

end
end Voronoi.Routes
