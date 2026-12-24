import Voronoi.Trials.Partition

/-!
# The unconstrained test is closed under the same operations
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

theorem Plain.partition (next : Plain μ W) (m : ℕ)
    (plan : ∀ S, T S → ∃ (β : Type) (z : Finset S.label → β),
      (S.M.image z).card ≤ m ∧ ∀ i ∈ S.M, W (S.piece z i)) :
    Plain μ T :=
  Rule.plain (J:=0) (γ:=0) (next.rule.partition m plan)

theorem Plain.either (a : Plain μ T) (b : Plain μ U) : Plain μ (fun S => T S ∨ U S) :=
  Rule.plain (J:=0) (γ:=0) (a.rule.either b.rule)

theorem Plain.mono (a : Plain μ W) (l : ∀ S, T S → W S) : Plain μ T := by
  obtain ⟨R,b,f,bs,fs,t⟩ := a
  exact ⟨R,b,f,bs,fs,fun h q S e => t h q S (l S e)⟩

end
end Voronoi.Trials
