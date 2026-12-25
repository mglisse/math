import Voronoi.NamedRows.Windows

/-!
# Allowing the cost of the pinned test to depend on height
-/

namespace Voronoi.NamedRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {γ : Type} {name : S.label → S.label → γ} {w : Finset S.label → ℝ}
variable {p : Finset S.label → R3 × ℝ} {D₀ : DiameterRows.Scheme d} {J' : ℕ}
variable {x₀ y₀ : ℕ → ℕ}

theorem price (d : ℕ) (pg : 1 ≤ G) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ L, ∀ {x₀ y₀ : ℕ → ℕ},
      Rate .height 0 x₀ → Rate .height 1 y₀ →
      ∃ x y, Rate .height 0 x ∧ Rate .height 1 y ∧
        ∀ {S : Sample R3 (some d)} {γ : Type} {name : S.label → S.label → γ}
          {w : Finset S.label → ℝ} {h : ℕ}, 0 < x₀ h →
          Bound S name w G h L (x₀ h) (y₀ h) → Short S name w h L (x h) (y h) K := by
  obtain ⟨ε,cfg,r⟩ := RadialMoves.estimate
  obtain ⟨K,z⟩ := EscapeRows.gap pg cfg
  refine ⟨K,pg.trans z.bigger,?_⟩
  intro L x₀ y₀ t k
  obtain ⟨x,y,u,v,s⟩ := r d L
  exact ⟨_,_,u.mul t,(u.rise.add (.const 1)).mul (k.add v),fun p => windows z p (s _)⟩

end
end Voronoi.NamedRows
