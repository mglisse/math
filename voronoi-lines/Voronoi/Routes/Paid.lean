import Voronoi.Routes.Names

/-!
# Paying for both spatial traversals
-/

namespace Voronoi.Routes

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
variable {s : ℕ → Compass.Settings p}

theorem paid (p : Plot.Parameters χ) (F : ℕ) (z : Tier.Rate .height 0 p.angles.labels) :
    Needle.Uniform (Compass.Paid p F) (Tier.Rate .height 2) := by
  obtain ⟨s,a⟩ := settings p z
  have v := (Rates.expense a.length a.cost).add (Rates.lanes a.length F)
  refine ⟨_,v,fun h _ b => ⟨s h,Depot.allowed ((by decide : 2 ≤ 3).trans (s h).many)
    ((Nat.le_add_right ..).trans b),(Nat.le_add_left ..).trans b⟩⟩

end
end Voronoi.Routes
