import Voronoi.TravelTest.Width

/-!
# Single exponential for both types of travel
-/

namespace Voronoi.TravelTest

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel Synchrony
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h k B : ℕ} {T A : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {V : ℕ → Motion χ} {E : Finset (S.label × S.label)}

open Tier Towers

theorem graph (χ : Option ℕ) :
    ∃ C : ℕ, ∀ (S : Sample R3 χ) ⦃T : ℝ⦄ ⦃U : R3⦄ ⦃F : S.label → S.label → Prop⦄
      ⦃n : ℕ⦄ ⦃E : Finset (S.label × S.label)⦄,
      Rows S T U F n → (logStar S.n+2)^C ≤ n → (∀ e ∈ E, F e.1 e.2) →
      E.card ≤ 2^((logStar S.n+2)^C)*S.n := by
  obtain ⟨C,h⟩ := weighted χ
  refine ⟨C,?_⟩
  intro S T U F n E u m sub
  simpa [Sample.n] using h S u m sub (fun _ => 1)

end
end Voronoi.TravelTest
