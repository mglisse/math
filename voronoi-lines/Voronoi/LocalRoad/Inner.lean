import Voronoi.LocalRoad.Costs

/-!
# The normal test on thin marks
-/

namespace Voronoi.LocalRoad

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel Synchrony Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f f₀ g₀ x y : ℕ → ℕ} {V : ℕ → Motion χ}
variable {p : Polar.Test R3 q χ} {g : Finset S.label → Finset S.label}
variable {z₀ : Finset S.label → R3} {b₁ N₀ : ℕ}

def Inner (P : Angles χ) (b : ℕ → ℕ) (g : ℕ → ℕ) (m : ℕ) :=
  ∀ (S : Sample R3 χ) T D U, Patch (P.atQ (levels S.n)) S T D U → Travel.Thin S T →
    Tandem.Draw R3 (b (levels S.n)) (Road.gap P) (g (levels S.n)) m S

theorem inner (t : Rate .height 0 P.labels) :
    ∃ (m : ℕ) (b g : ℕ → ℕ), Rate .height 0 b ∧ Rate .height 1 g ∧ Inner P b g m := by
  obtain ⟨l,f,u,v,d⟩ := TravelTest.travel χ
  obtain ⟨B,h⟩ := Spatial.packing R3 4000
  exact ⟨B*2+1,_,_,rows_cost P u,cost_bound t u v,
    fun _ _ _ _ => draw P d h⟩

end
end Voronoi.LocalRoad
