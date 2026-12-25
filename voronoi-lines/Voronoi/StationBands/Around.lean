import Voronoi.StationBands.Selected

/-!
# All failures have local witnesses
-/

namespace Voronoi.StationBands

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {f : Frame R3} {s : ℝ} {w : Finset S.label → ℝ}
variable {T₈ : Table S Z 8} {R₀ : Fin 8 → Set ℝ}
variable {s₁ : Bool} {x₀ y₀ : S.label}

theorem around (q : Front T₈ V E L w f G δ) (p : Long T₈ V E Y)
    (r : ∀ e ∈ E, ∀ z ∈ E, flag T₈ e = flag T₈ z) :
    Around T₈ V E L f := by
  intro F s ne h
  obtain ⟨O,u,t⟩ := p.origin q.toSeen s ne h
  exact ⟨O,u,intervals T₈ F O,stage (q.select s ((OrderIso.refl _).toOrderEmbedding)) ne t
    (fun e m z l => p.jump (h e m z l)) (fun e m z l => r e (s m) z (s l))⟩

end
end Voronoi.StationBands
