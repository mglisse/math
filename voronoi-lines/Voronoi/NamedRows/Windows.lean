import Voronoi.NamedRows.Trapped

/-!
# A whole window of pinned contacts, or a sequence of radial moves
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

open EscapeRows

theorem windows (cfg : Gap G ε K) (pb : 0 < b) (test : RadialMoves.Test d L h m J' ε)
    (bound : Bound S name w G h L b J) :
    Short S name w h L (m*b) ((m+1)*(J+J')) K := by
  intro Z β _ n T V E Y sz sync p many
  obtain ⟨s,win⟩ := EscapeRows.windows many
  exact cover (close T w Y G s)
    (fun _ sub i f => bound sz (sync.sub sub) ((p.restrict sub (s i)).weaken cfg.bigger) f)
    (fun _ sub f => moving p cfg win pb test sz sub f)

end
end Voronoi.NamedRows
