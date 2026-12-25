import Voronoi.TravelRate.Packet
import Voronoi.MovingPairs.Exponents

/-!
# One exponent suffices for both conditions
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

theorem price_bound (χ : Option ℕ) :
    ∃ C : ℕ, ∀ (S : Sample R3 χ) ⦃F : S.label → S.label → Prop⦄
      ⦃E : Finset (S.label × S.label)⦄,
      Tested S F ((logStar S.n+2)^C) → (∀ e ∈ E, F e.1 e.2) →
      Timeline.Cheap E (2^((logStar S.n+2)^C)) := by
  obtain ⟨m,paths⟩ := LinearSlice.finite_paths
  obtain ⟨C,h⟩ := MovingPairs.together ((rows .height χ m).add (length .height χ m))
    (density .height χ m)
  refine ⟨C,?_⟩
  intro S F E t sub p
  exact (weighted paths t (h S.n).1 sub p).trans (Nat.mul_le_mul_right _ (h S.n).2)

end
end Voronoi.TravelRate
