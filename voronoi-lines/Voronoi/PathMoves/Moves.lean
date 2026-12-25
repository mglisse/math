import Voronoi.PathMoves.Step

/-!
# The radial test controls the edges that escape in every window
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

theorem moves (p : NodeRows.Bound T V E L w Y r C K) (cfg : Gap C G ε K)
    (win : EscapeRows.Windows s) (f : Free T r Y G s E s₀) :
    RadialMoves.Moves (EscapeRows.row T s s₀) V E L Y ε :=
  ⟨⟨p.copies,p.core,fun _ l _ => p.outer _ l _⟩,
    fun _ l i a => positive p cfg f l i a,
    fun _ _ l _ u eq _ _ lt => step p cfg f win l u eq lt⟩

theorem moving [Fintype Z] (p : NodeRows.Bound T V E L w Y r C K) (cfg : Gap C G ε K)
    (win : EscapeRows.Windows s) (pb : 0 < b) (test : RadialMoves.Test d L h m J ε)
    (size : LocalKeys.Size Z h) (sub : F ⊆ E)
    (f : ∀ i, ∀ e ∈ F, ¬Fixed (T.pick (s i)) Y (r ∘ s i) G e) : ThinAt V F J := by
  obtain ⟨s₀,t⟩ := free pb f
  exact test size (moves (restrict p sub (Fin.castLEOrderEmb le_rfl)) cfg win t) le_rfl

end
end Voronoi.PathMoves
