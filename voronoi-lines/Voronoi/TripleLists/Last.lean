import Voronoi.TripleLists.Reduce
import Voronoi.Brace.Tools
import Voronoi.Current.Angles

/-!
# Choosing an aperture and reducing to the remaining bundles
-/

namespace Voronoi.TripleLists

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths ShortPairs Needle Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ}
variable {d n b h k : ℕ} {J K η δ H G c A ε : ℝ}
variable {p : Plot.Parameters (some d)}

theorem prepare (P : Angles χ) (h : 0 < δ) :
    ∃ p : Plot.Parameters χ, p.angles = P ∧ p.c ≤ δ ∧ Brace.Tools p := by
  obtain ⟨p,h₀,_,x,l,v⟩ := Tripod.prepare P (1/δ) (1000*(Ticks.tick Brace.factor+1))
  refine ⟨p,h₀,?_,v,?_,(Ticks.upper _).le.trans (Ticks.grow (by omega))⟩
  · rw [div_mul_eq_mul_div,one_mul] at x
    exact (div_le_one h).mp x
  exact mul_pos (by norm_num) v.space.positive

theorem last (cfg : StationRows.Setup d b k H G δ) (pc : p.c ≤ δ) (z : GateLists.Enough p) :
    Guard.Bound (χ:=some d) Needle.Three (Rate .height 1) :=
  reduce p.units (Ticks.pos p.depth) (by norm_num : (1:ℝ) ≤ 10^40) (by decide : 1 ≤ 101)
    (patterns (by linarith only [p.units.narrow]) (by norm_num) (GateLists.input cfg pc z))

end
end Voronoi.TripleLists
