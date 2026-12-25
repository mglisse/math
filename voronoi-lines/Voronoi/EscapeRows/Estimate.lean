import Voronoi.EscapeRows.Test

/-!
# Polynomial length and single exponential cost
-/

namespace Voronoi.EscapeRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {s : Fin m → (Fin b ↪o Fin n)} {s₀ : Fin m → Z → Fin b}
variable {a₁ a₂ : Fin m} {u₁ u₂ : Fin b} {J' : ℕ}

theorem estimate (d : ℕ) (pg : 1 ≤ G) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ L b J, 0 < b →
      ∃ x y, Rate .height 0 x ∧ Rate .height 1 y ∧
        ∀ {S : Sample R3 (some d)} {w : Finset S.label → ℝ},
          AnchorRows.Bound S w G L b J → ∀ h, ShortTest S w h L (x h) (y h) K := by
  obtain ⟨ε,cfg,r⟩ := RadialMoves.estimate
  obtain ⟨K,z⟩ := gap pg cfg
  refine ⟨K,pg.trans z.bigger,?_⟩
  intro L b J pb
  obtain ⟨x,y,u,v,s⟩ := r d L
  exact ⟨_,_,u.mul (.const b),(u.rise.add (.const 1)).mul ((Rate.const J).add v),
    fun a h => test z pb (s h) a⟩

end
end Voronoi.EscapeRows
