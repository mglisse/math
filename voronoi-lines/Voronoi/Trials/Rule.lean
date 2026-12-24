import Voronoi.Span.Uniform
import Voronoi.Guard.All

/-!
# Counting observations in diameter tests
-/

namespace Voronoi.Trials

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

/-- The parameter h can be held fixed while applying a test to an
arbitrary sample or any of its subsets. Only the diagonal price is used
when we count marks. -/
def Rule (μ : Basis) (J γ ρ : ℝ) (T : Sample R3 χ → Prop) : Prop :=
  ∃ (R : ℝ) (b : ℕ → ℕ) (u : ℕ → ℕ → ℕ), Rate μ 0 b ∧ Rate μ 2 (fun h => u h h) ∧
    ∀ h q S, T S → ∀ D : Series S S.d (b h) R, Guard.Separate J γ ρ D →
      Sparse univ D.record q (u h (levels S.n))

/-- The corresponding test with no separation hypothesis. -/
def Plain (μ : Basis) (T : Sample R3 χ → Prop) : Prop :=
  ∃ (R : ℝ) (b : ℕ → ℕ) (u : ℕ → ℕ → ℕ), Rate μ 0 b ∧ Rate μ 2 (fun h => u h h) ∧
    ∀ h q S, T S → ∀ D : Series S S.d (b h) R,
      Sparse univ D.record q (u h (levels S.n))

end
end Voronoi.Trials
