import Voronoi.EscapeRows.Price

/-!
# Reduction to trapped observations and radial motions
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

theorem test (cfg : Gap G ε K) (pb : 0 < b) (test : RadialMoves.Test d L h m J' ε)
    (bound : AnchorRows.Bound S w G L b J) :
    ShortTest S w h L (m*b) ((m+1)*(J+J')) K := by
  intro Z β _ n T V E Y sz p many
  obtain ⟨s,win⟩ := windows many
  exact cover (close T w Y G s)
    (fun _ sub i f => small p cfg bound sub i f)
    (fun _ sub f => moving p cfg win pb test sz sub f)

end
end Voronoi.EscapeRows
