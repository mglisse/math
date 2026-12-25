import Voronoi.TravelRate.Cost

/-!
# Single-exponential density for local slabs and common travel
-/

namespace Voronoi.TravelRate

open Finset Exponent Exponent.Count Nearest Travel Synchrony LocalTravel Tier Towers
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m k l h J q : ℕ} {E : Finset (S.label × S.label)}
variable {r r' : Fin (S.k+2)} {σ : Bool → Bool}
variable {R : Ribbon.Rows S F n} {D : Fin n → Edges F → ℝ}
variable {f g : ℕ → ℕ} {μ : Basis}

theorem graph (χ : Option ℕ) :
    ∃ C : ℕ, ∀ (S : Sample R3 χ) ⦃F : S.label → S.label → Prop⦄
      ⦃E : Finset (S.label × S.label)⦄,
      Tested S F ((logStar S.n+2)^C) → (∀ e ∈ E, F e.1 e.2) →
      E.card ≤ 2^((logStar S.n+2)^C)*S.n := by
  obtain ⟨C,h⟩ := price_bound χ
  refine ⟨C,?_⟩
  intro S F E t sub
  simpa [Sample.n] using h S t sub (fun _ => 1)

end
end Voronoi.TravelRate
