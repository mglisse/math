import Voronoi.Routes.Wide

/-!
# The test for repeated names
-/

namespace Voronoi.Routes

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
variable {s : ℕ → Compass.Settings p}

theorem gained (p : Plot.Parameters χ) (z : Tier.Rate .height 0 p.angles.labels) :
    Needle.Uniform (Gain.Paid p) (Tier.Rate .height 2) := by
  obtain ⟨s,a⟩ := settings p z
  have v := Rates.expense a.count a.charge
  exact ⟨_,v,fun h _ b => ⟨s h,
    Depot.allowed ((by decide : 2 ≤ 3).trans (Nat.le_add_left _ _)) b⟩⟩

end
end Voronoi.Routes
