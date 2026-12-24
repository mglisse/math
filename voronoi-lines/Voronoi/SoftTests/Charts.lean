import Voronoi.SoftTests.Model

/-!
# Placing the marks in short-chord charts
-/

namespace Voronoi.SoftTests

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier (Rate)
attribute [local instance] Exposure.geometry
open Breadth Paths Copies ShortPairs Soft
variable {r κ : ℝ}

theorem charts (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels)
    (d : Chords.Parameters P (1/20) B A J R)
    (b : Parameters K B η) :
    Guard.Bound (χ:=χ) (Charts K η (P.atQ 0).δ B) (Rate μ 2) := by
  refine model_count pv pz d (Clusters.cost_big (factor_big b.pk)) b.pe b.le (K:=1000000000000*K) ?_
  rintro S ⟨D₀,a,t,p⟩ U sub
  have g := p.sub sub
  refine ⟨fun x y => D₀ x ∧ D₀ y,g.limits,g.placed b,?_,fun _ _ _ e => g.outer b d.room e⟩
  intro β inst π₀ name R m n₀ steps enough
  exact Opposite.short_test g.setup steps (fun _ _ _ e => g.inner b e) enough

end
end Voronoi.SoftTests
