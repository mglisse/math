import Voronoi.Routes.Gain
import Voronoi.Slide.Tests

/-!
# The two tests at fine nodes
-/

namespace Voronoi.Routes

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
variable {s : ℕ → Compass.Settings p}

theorem sliding (p : Plot.Parameters χ) (a : Current.Profile .height V) (z : Tier.Rate .height 0 p.angles.labels) :
    Needle.Uniform (Slide.Paid p) (Tier.Rate .height 2) := by
  obtain ⟨D,q⟩ := Spatial.packing (R3 × ℝ) (64*10^30+2)
  have length : Tier.Rate .height 1 (fun h => Slide.count (V h) D) :=
    (Rates.horizon D a.need).add (.const 2)
  have cost : Tier.Rate .height 2 (fun h => Slide.pay (V h) h) :=
    (a.price (fun h => (V h).need)).density
  have c := Rates.expense length cost
  obtain ⟨_,u,k⟩ := paid p 0 z
  refine ⟨_,c.add u,?_⟩
  rintro h n l S f s w w' rfl o
  let W := V (levels S.n)
  have d : Depot.Allowed (levels S.n) n (Slide.count W D) (Slide.pay W (levels S.n)) :=
    Depot.allowed (Nat.le_add_left _ _) ((Nat.le_add_right ..).trans l)
  have v := k _ _ ((Nat.le_add_left ..).trans l)
  exact ⟨fun _ _ => Slide.cells W o.left q d,fun _ _ => Slide.cells W o.right q d,
    fun _ mi x => Sentry.short v rfl o.left mi x⟩

end
end Voronoi.Routes
