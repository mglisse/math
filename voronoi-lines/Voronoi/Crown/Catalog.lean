import Voronoi.Crown.Split

/-!
# Variable contact tests in the presence of exceptional observations
-/

namespace Voronoi.Crown

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder Tier
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {b n k q L C h m D : ℕ} {R K ε s t d r δ η J : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {d₀ : ℕ} {f g x₀ y₀ : ℕ → ℕ} {V : ℕ → Short.Motion χ} {Z : Short.Angles χ}

theorem weak_tests (d : ℕ) : Tests μ (some d) := by
  obtain ⟨V,u⟩ := Current.motion_for μ (some d)
  obtain ⟨Z,t⟩ := Current.angles_for μ (some d)
  exact split ((checks d).test (single_test d)).long_test u t

end
end Voronoi.Crown
