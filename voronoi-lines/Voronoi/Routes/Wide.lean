import Voronoi.Routes.Paid
import Voronoi.Compass.WideTest

/-!
# The test for wide steps
-/

namespace Voronoi.Routes

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
variable {s : ℕ → Compass.Settings p}

theorem wide (p : Plot.Parameters χ) (F : ℕ) (z : Tier.Rate .height 0 p.angles.labels) :
    Needle.Uniform (Compass.WideTest p F) (Tier.Rate .height 2) := by
  obtain ⟨g,b,z⟩ := paid p F z
  exact ⟨g,b,fun h n l _ _ s _ _ a o d =>
    Compass.path (z _ _ l) a o (Compass.wide_test s d)⟩

end
end Voronoi.Routes
