import Voronoi.PathMoves.Cover

/-!
# The window reduction preserves both growth rates
-/

namespace Voronoi.PathMoves

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps NodeRows Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ} {r : Fin n → Z → ℝ}
variable {γ : Type} {name : S.label → S.label → γ} {π₀ : γ → S.label}
variable {s : Fin m → (Fin b ↪o Fin n)} {s₀ : Fin m → Z → Fin b}
variable {a₁ a₂ : Fin m} {u₁ u₂ : Fin b} {J' : ℕ}

theorem price (d : ℕ) (pc : 1 ≤ C) (pg : 1 ≤ G) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ L, ∀ {x₀ y₀ : ℕ → ℕ},
      Rate .height 0 x₀ → Rate .height 1 y₀ →
      ∃ x y, Rate .height 0 x ∧ Rate .height 1 y ∧
        ∀ {S : Sample R3 (some d)} {γ : Type} {name : S.label → S.label → γ}
          {w : Finset S.label → S.label → S.label → ℝ} {h : ℕ}, 0 < x₀ h →
          Test S name w G h L (x₀ h) (y₀ h) → NodeRows.Test S name w C K h L (x h) (y h) := by
  obtain ⟨ε,cfg,r⟩ := RadialMoves.estimate
  obtain ⟨K,z⟩ := gap pc pg cfg
  refine ⟨K,z.plenty,?_⟩
  intro L x₀ y₀ t k
  obtain ⟨x,y,u,v,s⟩ := r d L
  exact ⟨_,_,u.mul t,(u.rise.add (.const 1)).mul (k.add v),fun p => cover z p (s _)⟩

end
end Voronoi.PathMoves
