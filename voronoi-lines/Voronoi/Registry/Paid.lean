import Voronoi.Registry.Normal
import Voronoi.Inset.Order

/-!
# Access to the short-pair records
-/

namespace Voronoi.Registry

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u v : ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
open Tier

theorem paid (p : Plot.Parameters χ) (z : Tier.Rate .height 0 p.angles.labels) :
    Needle.Uniform (Inset.Paid p) (Tier.Rate .height 2) := by
  obtain ⟨s,a⟩ := Routes.settings p z
  have v := Rates.expense ((Rate.const 2).mul a.length) a.cost
  exact ⟨_,v,fun h _ l => ⟨s h,Depot.allowed (by have := (s h).many; omega) l⟩⟩

end
end Voronoi.Registry
