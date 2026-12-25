import Voronoi.TopPins.Sides

/-!
# Choosing a common side and sign on a subsequence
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

def slots (b : ℕ) := Fintype.card (Bool × Bool) * TopTurns.steps b + 1
def cost (b J L : ℕ) :=
  LocalTilt.price (slots b) (Fintype.card (Bool × Bool)) (StationBands.price b J*L)

variable (cfg : StationRows.Setup d b J H G δ) (pc : c ≤ δ)
variable (data : Powers.Ready S D₁ w c ε η R a₀ t₁ P₀)
include cfg pc data

theorem count (L : ℕ) :
    PinTest S D₁ w H L (slots b) (cost b J L) := by
  intro Z β _ V E T Y p
  have high : Fintype.card (Bool × Bool) * TopTurns.steps b < slots b := Nat.lt_succ_self _
  refine LocalTilt.layers (Word T w P₀ Y H) (fun _ m i => present p P₀ m i)
    (TopTurns.positive _) high ?_
  intro F sub t a fit
  exact sides cfg pc data (restrict p sub t) a (fun _ m i => pick (fit _ m i))

end
end Voronoi.TopPins
