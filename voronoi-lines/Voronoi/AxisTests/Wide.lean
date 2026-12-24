import Voronoi.AxisTests.Diameter

/-!
# A bounded ratio of radius to diameter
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

theorem wide (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (H : ℝ) : Feasible (χ:=χ) 0 (fun _ => Wide H) (Rate μ 2) := by
  refine Trials.count pv pz (U:=Wide H) ?_ ?_
  · intro S p O F m i hi
    change S.r i/1 ≤ H*(S.d i/1)
    rw [div_one,div_one]
    exact p _ (m hi)
  have t : Plain μ (χ:=χ) (LargeDiameter.Close H) := by
    refine ⟨80400,_,fun h => (V h).price (V h).need,(Rate.const 2).mul pv.need,pv.cap _,?_⟩
    intro w q S h D
    exact D.advancing_with ((V w).test q) le_rfl (c:=1/4) (C:=201)
      (by norm_num) (by norm_num) (by norm_num) h.1.1
      (fun i hi j hj gap => LargeDiameter.advance h i hi j hj (by
        linarith only [gap,S.positive_d i hi]))
  obtain ⟨m,u,i⟩ := Exponent.mesh R3 (H+201) (by norm_num : (0:ℝ) < 1/16)
  refine t.partition m ?_
  intro S s
  have g : LargeDiameter H S := s
  refine ⟨Fin m,u ∘ LargeDiameter.view S,(card_le_univ _).trans (by simp),?_⟩
  intro j _
  let f := u ∘ LargeDiameter.view S
  have sub : (S.piece f j).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨g.sub sub,fun a h b l => i _ _ (g.bounded a (sub h)) (g.bounded b (sub l)) ?_⟩
  exact (mem_fiber.mp h).2.trans (mem_fiber.mp l).2.symm

end
end Voronoi.AxisTests
