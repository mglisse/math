import Voronoi.AxisTests.Across

/-!
# A diameter test with one forbidden configuration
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

theorem diameter (p : Tuning P A H B K c M γ ρ) (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) : Rule μ (χ:=χ) (4*K) γ ρ (Nearby.Window A H) := by
  have large := large pv p.pg (by linarith only [p.short,p.low])
  refine ((across p pv pz).either large.rule).partition 2 ?_
  intro S w
  let f := fun i => decide (∃ x ∈ i, ‖S.Q i x‖ ≤ γ*S.d i)
  refine ⟨Bool,f,(card_le_univ _).trans (by decide),?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  by_cases z : f i = true
  · exact .inl ⟨w.sub sub,fun _ hj => of_decide_eq_true ((eq _ hj).trans z)⟩
  · refine .inr ⟨w.sm.1.sub sub,?_⟩
    intro j hj x hx
    exact (lt_of_not_ge (fun e => z ((eq _ hj).symm.trans (decide_eq_true ⟨x,hx,e⟩)))).le

end
end Voronoi.AxisTests
