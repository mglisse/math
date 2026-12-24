import Voronoi.Trials.Plain

/-!
# Classification by position relative to the axis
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

theorem Plain.classify (η : ℝ) (next : Plain μ (fun S => T S ∧ Classified η S))
    (sub : ∀ S, T S → ∀ U, ∀ h : U ⊆ S.M, T (S.within U h)) : Plain μ T := by
  refine next.partition 16 ?_
  intro S s
  obtain ⟨β,z,sz,g⟩ := Feasible.classes S η
  exact ⟨β,z,sz,fun i hi => ⟨sub _ s _ (fun _ h => (mem_fiber.mp h).1),g i hi⟩⟩

end
end Voronoi.Trials
