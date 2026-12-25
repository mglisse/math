import Voronoi.EscapeRows.Step

/-!
# A new table with one escaping observation per window and pair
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

theorem moves (p : Series T V E L w Y K) (cfg : Gap G ε K)
    (win : Windows s) (f : Free T w Y G s E s₀) :
    RadialMoves.Moves (row T s s₀) V E L Y ε :=
  ⟨⟨p.copies,p.core,fun _ l _ => p.outer _ l _⟩,
    fun _ l i a => positive p (zero_lt_one.trans_le cfg.large) f l i a,
    fun _ _ l _ u eq _ _ lt => step p cfg win f l u eq lt⟩

theorem small (p : Series T V E L w Y K) (cfg : Gap G ε K)
    (bound : AnchorRows.Bound S w G L b J) (sub : F ⊆ E) (i : Fin m)
    (f : ∀ e ∈ F, close T w Y G s e i) : ThinAt V F J :=
  bound ((p.restrict sub (s i)).weaken cfg.bigger) f

end
end Voronoi.EscapeRows
