import Voronoi.Registry.Book
import Voronoi.Merger.Test

/-!
# A single family of row identifiers on a selected grid
-/

namespace Voronoi.Registry

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u v : ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
open Tier

open Iris

theorem ready (z : Tier.Rate .height 0 p.angles.labels) (m : ℕ) :
    ∃ u, Tier.Rate .height 2 u ∧ Merger.Ready p m u := by
  obtain ⟨u,x,v⟩ := normals z
  refine ⟨_,x,?_⟩
  intro S f s I K₀ n y q
  apply (select y.mem f q m).map
  rintro J j _ ⟨g,c⟩
  obtain ⟨key,w⟩ := v (y.sub j) (by decide)
  obtain ⟨t,a,h⟩ := rows c w
  exact ⟨g,key,t,a,c,h⟩

end
end Voronoi.Registry
