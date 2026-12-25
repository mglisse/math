import Voronoi.EscapeRows.Seen

/-!
# Pairs with an escape in every window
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

theorem moving [Fintype Z] (p : Series T V E L w Y K) (cfg : Gap G ε K)
    (win : Windows s) (pb : 0 < b) (test : RadialMoves.Test d L h m J ε)
    (size : LocalKeys.Size Z h) (sub : F ⊆ E)
    (f : ∀ i, ∀ e ∈ F, ¬close T w Y G s e i) : ThinAt V F J := by
  obtain ⟨s₀,t⟩ := free pb f
  exact test size (moves (p.restrict sub (Fin.castLEOrderEmb le_rfl)) cfg win t) le_rfl

end
end Voronoi.EscapeRows
