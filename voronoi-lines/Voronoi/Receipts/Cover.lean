import Voronoi.Assignments.Count
import Voronoi.Launch.Entrance

/-!
# An upper bound that applies to all smaller samples
-/

namespace Voronoi.Receipts

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry
open Subsets
variable {β : Type}

theorem cover (a : Rate μ 2 f) :
    ∃ g, Rate μ 2 g ∧ ∀ {m n}, m ≤ n → f m ≤ g n := by
  have upper : ∃ g, Rate μ 2 g ∧ Monotone g ∧ ∀ h, f h ≤ g h := by
    cases μ with
    | height => exact a.majorize
    | exponential => exact a.envelope
  obtain ⟨g,b,c,t⟩ := upper
  exact ⟨g,b,fun l => (t _).trans (c l)⟩

end
end Voronoi.Receipts
