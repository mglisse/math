import Voronoi.GateLists.Witness
import Voronoi.RampRows.Stock
import Voronoi.GainRows.Price

/-!
# Simultaneous costs for all lists up to the return step
-/

namespace Voronoi.GateLists

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {I I₁ : Finset (Finset S.label)} {r₁' : Finset S.label → s.Cell}
variable {K₀ D₂ n₀ : ℕ} {name : Finset S.label → ℕ} {best : Finset S.label → Finset S.label}

structure Entrance (p : Plot.Parameters (some d)) (F h n : ℕ) : Prop where
  start : RampRows.Launch p F h n
  wide : CompassRows.Paid p F h n
  seen : SlideRows.Paid d h n
  starts : CompassRows.Paid p 0 h n
  gain : GainRows.Paid p h n
  prices : Needle.Available (χ:=some d) h n
  positive : 1 ≤ n
  enough : F ≤ n

theorem entrance (cfg : StationRows.Setup d b J H G δ) (pc : p.c ≤ δ) (F : ℕ) :
    Needle.Uniform (Entrance p F) (Rate .height 1) := by
  have a := RampRows.merge (RampRows.launch cfg pc F) (CompassRows.paid cfg pc F)
  have c := RampRows.merge (SlideRows.paid d) (CompassRows.paid cfg pc 0)
  have u := RampRows.merge (GainRows.paid cfg pc) (prices (some d))
  have v : Needle.Uniform (fun _ n => F+1 ≤ n) (Rate .height 1) :=
    ⟨_,.const (F+1),fun _ _ h => h⟩
  obtain ⟨f,s,y⟩ := RampRows.merge (RampRows.merge a c) (RampRows.merge u v)
  refine ⟨f,s,?_⟩
  intro h n l
  obtain ⟨⟨⟨r,t⟩,x,b⟩,⟨g,z⟩,p₀⟩ := y _ _ l
  exact ⟨r,t,x,b,g,z,by omega,by omega⟩

end
end Voronoi.GateLists
