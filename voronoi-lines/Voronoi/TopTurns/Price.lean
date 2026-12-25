import Voronoi.TopTurns.Front
import Voronoi.ShortCore.Sampling

/-!
# The cost for a fixed choice of endpoint and sign
-/

namespace Voronoi.TopTurns

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars NodeRows TopRows TopWalk
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ}
variable {D₁ a₀ t₁ : Finset S.label → ℝ} {P₀ : Stations.Data S.label} {τ : Bool}

def steps (b : ℕ) := ShortCore.span (b*9+1) 5

theorem positive (b : ℕ) : 0 < steps b := Nat.succ_pos _

theorem graph (cfg : StationRows.Setup d b J H G δ) (pc : c ≤ δ)
    {U₀ : Table S Z (steps b)} (p : Fixed U₀ V E L D₁ w Y c ε η R H a₀ t₁ P₀ τ) :
    ThinAt V E (StationBands.price b J*L) := by
  obtain ⟨t,a,h⟩ := ShortCore.sample (b:=b*9+1) (k:=5)
  exact StationBands.graph (front p pc cfg.margin a h) (p.separated a h) cfg.test

end
end Voronoi.TopTurns
