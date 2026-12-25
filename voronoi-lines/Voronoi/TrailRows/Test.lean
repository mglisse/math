import Voronoi.TrailRows.Relay

/-!
# A constant size test with arbitrarily shortened upper scales
-/

namespace Voronoi.TrailRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps NodeRows TopRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {p q₀ D₁ r₁ : Finset S.label → ℝ} {g : Frame R3} {P₀ : Stations.Data S.label}
variable {guard₀ : Finset S.label → S.label → S.label → Prop} {o₀ : S.label → S.label → Bool}

theorem test (cfg : StationRows.Setup d b J H G δ) (pc : c ≤ δ) (high : 10^30 ≤ H)
    (ready : Powers.Ready S (Tilted.start q₀) (Tilted.scale S) c ε η R p q₀ P₀)
    (r : Returns S D₁ guard₀ q₀ m) (L : ℕ) :
    PinTest S D₁ (mask S guard₀) H L
      (ShortCore.span (TopPins.slots b) m) (TopPins.cost b J L) := by
  intro Z β _ V E T Y h
  obtain ⟨t,_,s⟩ := ShortCore.sample (b:=TopPins.slots b) (k:=m)
  exact TopPins.count cfg pc ready L ((mark h high).skip r (t:=t) s)

end
end Voronoi.TrailRows
