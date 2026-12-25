import Voronoi.NamedKeys.Pieces
import Voronoi.EscapeRows.Estimate
import Voronoi.EqualBoxes.Apply

/-!
# Passing consistent names to the pinned observations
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

def Bound (S : Sample R3 (some d)) (name : S.label → S.label → γ)
    (w : Finset S.label → ℝ) (G : ℝ) (h L b J : ℕ) :=
  ∀ {Z β : Type} [Fintype Z] {E : Finset Z} {V : Bool → Z → β} {T : Table S Z b} {Y : Z → R3},
    LocalKeys.Size Z h → StarSelect.Synced name V E T.l →
    Series T V E L w Y G → AnchorRows.Trapped T E w Y G → ThinAt V E J

def Short (S : Sample R3 (some d)) (name : S.label → S.label → γ)
    (w : Finset S.label → ℝ) (h L n J : ℕ) (G : ℝ) :=
  ∀ {Z β : Type} [Fintype Z] {m : ℕ} {T : Table S Z m} {V : Bool → Z → β}
    {E : Finset Z} {Y : Z → R3}, LocalKeys.Size Z h → StarSelect.Synced name V E T.l →
    Series T V E L w Y G → n ≤ m → ThinAt V E J

theorem Bound.gap (p : Bound S name w G h L b J) (l : G ≤ K) :
    Bound S name w K h L b J := by
  intro Z β _ E V T Y size sync r v
  apply p size sync (r.weaken l)
  intro e m i
  obtain ⟨a,u⟩ := v _ m i
  exact ⟨a,fun j => (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans (u j)⟩

end
end Voronoi.NamedRows
