import Voronoi.PathMoves.Moves

/-!
# Splitting edges by a window of close returns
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

theorem cover (cfg : Gap C G ε K) (pb : 0 < b) (test : RadialMoves.Test d L h m J' ε)
    (bound : Test S name w G h L b J) :
    NodeRows.Test S name w C K h L (m*b) ((m+1)*(J+J')) := by
  intro Z β _ V E T Y r sz sync p
  obtain ⟨s,win⟩ := EscapeRows.windows (le_refl (m*b))
  exact EscapeRows.cover (fun e i => Fixed (T.pick (s i)) Y (r ∘ s i) G e)
    (fun _ sub i f => bound sz (sync.sub sub) (pinned (restrict p sub (s i)) cfg f))
    (fun _ sub f => moving p cfg win pb test sz sub f)

end
end Voronoi.PathMoves
