import Voronoi.Trials.Rule

/-!
# Ignoring the extra restriction on pairs of steps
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

theorem Plain.rule (a : Plain μ T) : Rule μ J γ ρ T := by
  obtain ⟨R,b,u,s,t,w⟩ := a
  exact ⟨R,b,u,s,t,fun h q S e D _ => w h q S e D⟩

theorem Rule.plain (a : Rule μ J γ 0 T) : Plain μ T := by
  obtain ⟨R,b,u,s,t,w⟩ := a
  refine ⟨R,b,u,s,t,fun h q S e D => w h q S e D ?_⟩
  intro i j _ l ml _ _ z
  exact (not_le_of_gt (by positivity : 0 < (100000:ℝ))) (le_of_mul_le_mul_right
    (by simpa using z.short : 100000 * S.d l ≤ 0 * S.d l) (S.positive_d l (D.sub i ml)))

end
end Voronoi.Trials
