import Voronoi.Threes.Patterns
import Voronoi.SoftTests.Input

/-!
# A uniform bound on every triple sample
-/

namespace Voronoi.Threes

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
attribute [local instance] Exposure.geometry
open Transverse ContactOrder Breadth Paths
variable {ε : ℝ} {D : ℕ}
open ShortPairs Needle

theorem triples (χ : Option ℕ) :
    Guard.Bound (χ:=χ) Needle.Three (Tier.Rate .height 2) := by
  obtain ⟨P,pz⟩ := Current.angles_for .height χ
  obtain ⟨V,pv⟩ := Current.motion_for .height χ
  obtain ⟨p,rfl,g⟩ := Brace.prepare P
  exact reduce pv pz p.units (Ticks.pos p.depth) (by norm_num : (1:ℝ) ≤ 10^40)
    (by decide : 1 ≤ 101)
    (patterns (by linarith only [p.units.narrow]) (by norm_num) (SoftTests.input g pz))

end
end Voronoi.Threes
