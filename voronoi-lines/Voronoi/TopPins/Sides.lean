import Voronoi.TopPins.Word

/-!
# The constant graph test on either side
-/

namespace Voronoi.TopPins

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars NodeRows TopRows TopWalk AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ}
variable {D₁ a₀ t₁ : Finset S.label → ℝ} {P₀ : Stations.Data S.label} {τ : Bool}

variable (cfg : StationRows.Setup d b J H G δ) (pc : c ≤ δ)
variable (data : Powers.Ready S D₁ w c ε η R a₀ t₁ P₀)
include cfg pc data

variable {T' : Table S Z (TopTurns.steps b)}

theorem left (p : Tight T' V E L D₁ w Y H)
    (same : ∀ e ∈ E, ∀ i, Word T' w P₀ Y H e i (false,τ)) :
    ThinAt V E (StationBands.price b J*L) :=
  TopTurns.graph (U₀:=T') (τ:=τ) cfg pc
    ⟨p,data,cfg.big,fun _ m i => (same _ m i).2,fun _ m i => (same _ m i).1⟩

theorem sides (p : Tight T' V E L D₁ w Y H) (a : Bool × Bool)
    (same : ∀ e ∈ E, ∀ i, Word T' w P₀ Y H e i a) :
    ThinAt V E (StationBands.price b J*L) := by
  obtain ⟨a,h⟩ := a
  cases a
  · exact left cfg pc data p same
  exact flip_thin (left (τ:=h) cfg pc data (swapped p data.limits.symm)
    (fun _ m i => word_swap data.limits.symm (same _ m i)))

end
end Voronoi.TopPins
