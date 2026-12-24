import Voronoi.Turning.Protected

/-!
# Separating protected and exposed marks
-/

namespace Voronoi.Turning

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
open Nearby Guard
variable {D : ℕ}

theorem both (p : Tuning P A H B K c M γ ρ) (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) :
    Bound (χ:=χ) (Patch A H) (Rate μ 2) := by
  refine (protected_count p pv pz).split (.from_feasible (AxisTests.exposed p pv pz)) ?_
  intro S w
  let f := fun i => decide (Guarded ρ S i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  by_cases z : f i = true
  · refine .inl ⟨w.sub sub,?_⟩
    intro j h
    obtain ⟨x,hx,c⟩ := (show Guarded ρ S j from of_decide_eq_true ((eq _ h).trans z))
    exact ⟨x,hx,c.sub sub⟩
  exact .inr (exposed p w sub (fun _ h e => z ((eq _ h).symm.trans (decide_eq_true e))))

end
end Voronoi.Turning
