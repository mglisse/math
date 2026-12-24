import Voronoi.AxisTests.Wide

/-!
# Counting the exposed marks
-/

namespace Voronoi.AxisTests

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
open Trials
variable {τ : ℝ}
open Nearby Guard
variable {p : Tuning P A H B K c M γ ρ}

theorem exposed (p : Tuning P A H B K c M γ ρ) (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) :
    Feasible (χ:=χ) 0 (fun _ => Exposed A H (4*K) γ ρ) (Rate μ 2) := by
  let T (S : Sample R3 χ) := Patch A H S ∧ ∀ i j, ¬Clash S (4*K) γ ρ i j
  refine Trials.count pv pz (U:=T) ?_ ?_
  · intro S w O F sub
    exact ⟨(w.1.shift O).sub sub,fun i j e => w.2 _ _ _ e.extend⟩
  obtain ⟨R,b,f,l,a,h⟩ := diameter p pv pz
  refine ⟨R,b,f,l,a,?_⟩
  rintro t q S ⟨g,w,r⟩ D
  exact h t q _ (w.window g) D (fun _ _ _ _ _ _ _ => r _ _)

end
end Voronoi.AxisTests
