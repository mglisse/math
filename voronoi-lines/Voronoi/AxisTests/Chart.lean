import Voronoi.AxisTests.Near

/-!
# One chart for the axis test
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

theorem chart (p : Tuning P A H B K c M γ ρ) (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) :
    Rule μ (χ:=χ) (4*K) γ ρ (fun S => Cluster A H γ S ∧ Along (spanC B) H S) := by
  let δ := min (1/100) (ρ/4)
  have pd : 0 < δ := by have h := p.pos; unfold δ; positivity
  have tiny : δ ≤ 1/100 := min_le_left _ _
  have low : 4*δ ≤ ρ := by linarith only [show δ ≤ ρ/4 from min_le_right _ _]
  have yes := near p pv pz pd tiny low
  have no := away pv pz p.big p.wide p.cap pd tiny
  refine (yes.either no.rule).partition 2 ?_
  rintro S ⟨w,sm,N,a⟩
  let f := fun i => decide (‖S.W N i‖ ≤ δ*S.d i)
  refine ⟨Bool,f,(card_le_univ _).trans (by decide),?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  by_cases z : f i = true
  · exact .inl ⟨w.sub sub,sm.sub sub,N,a.sub sub,fun _ hj =>
      of_decide_eq_true ((eq _ hj).trans z)⟩
  refine .inr ⟨sm.sub sub,N,a.sub sub,?_⟩
  intro j hj
  exact (lt_of_not_ge (fun e => z ((eq _ hj).symm.trans (decide_eq_true e)))).le

end
end Voronoi.AxisTests
