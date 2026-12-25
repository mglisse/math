import Voronoi.StationBands.Around

/-!
# Counting a graph with one contact moving out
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

variable {T' : Table S Z (n*9+1)}

def price (n J : ℕ) := ((n+1)*(J+1))*Fintype.card (Fin (n*9+1) → Bool)

theorem graph (q : Front T' V E L w f G δ) (p : Long T' V E Y)
    (pay : TurnStars.Test d n J (1/1000) G δ) :
    ThinAt V E (price n J*L) := by
  unfold price
  rw [mul_right_comm _ _ L,mul_assoc (n+1)]
  apply ThinCodes.finite (flag T')
  intro F s _ r
  apply StationStars.graph (q.select s ((OrderIso.refl _).toOrderEmbedding)) _ pay
  intro i
  let t := Stations.Series.test i
  refine around (q.select s t) (p.pick s t) ?_
  intro e m z u
  funext j
  exact congrFun (r e m z u) (t j)

end
end Voronoi.StationBands
