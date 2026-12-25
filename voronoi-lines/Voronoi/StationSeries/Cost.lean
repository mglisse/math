import Voronoi.StationSeries.Anchor

/-!
# The outer position for a station plan
-/

namespace Voronoi.StationSeries

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps StationRows RadialKeys AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P₀ : Stations.Data S.label} {τ ρ : Bool}
variable {t₀ : Fin b → Fin n} {J₀ : ℕ}
variable {w : Finset S.label → ℝ} {a₁ : Bool}

open Tier

theorem price (cfg : Setup d b J H G δ) (pc : c ≤ δ) (a : 0 < η) (h : η ≤ 1) (L : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ x y, Rate .height 0 x ∧ Rate .height 1 y ∧
      ∀ h (S : Sample R3 (some d)) {P₀ : Stations.Data S.label},
        Stations.Plan S c ε η R P₀ →
        ∃ p, RadialKeys.Keys S P₀.size η (4000/η) p ∧ LocalKeys.Test S.M p h L (x h) (y h) K := by
  obtain ⟨K₀,z,g⟩ := EscapeRows.estimate d (show 1 ≤ H by linarith only [cfg.big])
  obtain ⟨x,y,u,v,s⟩ := g L (slots b) (cost b J L) (Nat.succ_pos _)
  obtain ⟨K,l,f,t,r,w,fees⟩ := RadialKeys.estimate d L a h z u v
  refine ⟨K,l,f,t,r,w,?_⟩
  intro h S P₀ plan
  exact fees h S _ plan.report (s (anchor cfg pc plan L) h)

end
end Voronoi.StationSeries
