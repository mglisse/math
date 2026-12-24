import Voronoi.Span.Uniform
import Voronoi.Compass.Settings

/-!
# A local angle test at the height of the actual sample
-/

namespace Voronoi.Routes

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u : ℕ → ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}

open Breadth Synchrony

theorem angles (P : Angles χ) (z : Tier.Rate .height 0 P.labels) (pc : 0 < c) (high : 100*c ≤ (P.atQ 0).δ) :
    ∃ (l : ℕ → ℕ) (u : ℕ → ℕ → ℕ), Tier.Rate .height 1 l ∧ Tier.Rate .height 2 (fun h => u h h) ∧
      ∀ h, Slow (u h) ∧ Stations.AngleTest (χ:=χ) c (l h) (u h) := by
  obtain ⟨K,g⟩ := wide_gap pc (P.atQ 0).K
  obtain ⟨D,pack⟩ := Spatial.packing ℝ K
  obtain ⟨m,⟨p⟩⟩ := net
  let n := amount D (P.atQ 0).b
  let k := Fintype.card (Reading.Key m)
  let u := fun h j => Agreement.fees k (Current.rounds h) (n*2+1) j * P.labels j
  have t := (Rate.const (μ:=.height) (d:=1) (n*2+1))
  refine ⟨_,u,Rates.need (Current.can_exp .height) t,(Rates.sync (Current.can_exp .height) k t).mul z.rise.rise,fun h => ⟨?_,?_⟩⟩
  · exact (Agreement.Bound.sync k (Rates.turns h) (n*2+1)).slow.mul P.slow
  intro q S ε η J s w F l
  exact l.graph (j₀:=Rates.turns h) P q p g high pack le_rfl

end
end Voronoi.Routes
