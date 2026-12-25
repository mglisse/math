import Voronoi.TopWalk.Start

/-!
# Reading large stations in a neighborhood of four edges
-/

namespace Voronoi.TopWalk

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars NodeRows TopRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ}
variable {D₁ a₀ t₁ : Finset S.label → ℝ} {P₀ : Stations.Data S.label} {τ : Bool}

namespace Fixed
variable (p : Fixed T V E L D₁ w Y c ε η R H a₀ t₁ P₀ τ)
include p

theorem separated (g : ∀ i, 5 < (t i).val)
    (s : ∀ ⦃i j⦄, i < j → (t i).val+5+1 < (t j).val) :
    StationBands.Long (T.pick t) V E Y :=
  ⟨fun _ _ h i j => p.beyond h (g j) (p.pin _ h.root (t i)),
    fun _ _ h j => p.beyond h (g j) (fun i => p.base_scale h.root i true),
    fun _ _ h _ _ lt => p.spread h (s lt)⟩

end Fixed

end
end Voronoi.TopWalk
