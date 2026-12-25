import Voronoi.PathLengths.Start

/-!
# All the remaining edges form one series
-/

namespace Voronoi.PathLengths

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps NodeRows PathMoves
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ} {r : Fin n → Z → ℝ}
variable {γ : Type} {name : S.label → S.label → γ} {π₀ : γ → S.label}
variable {P₀ : S.label → S.label → Prop} {x₀ y₀ : S.label} {I₀ : Fin 5 → Finset S.label}

variable (p : Pinned T V E L (length S P₀) Y G)
variable (tag : ∀ e ∈ E, ¬P₀ (T.l e).1 (T.l e).2)
include p tag

theorem series (pg : 0 ≤ G) : RadialKeys.Series T V E L S.d Y G := by
  refine ⟨p.toSeen,fun _ _ => le_rfl,fun _ m => start p m (tag _ m) pg,
    fun _ m => near p m (tag _ m),?_,?_⟩
  · intro a e m z u eq i
    rw [← diam (tag e m)]
    exact p.close _ _ m _ u eq i
  intro a e m z u eq i j lt
  rw [← diam (tag e m),← diam (tag z u)]
  exact p.later _ _ m _ u eq i j lt

theorem trapped : AnchorRows.Trapped T E S.d Y G := by
  intro e m i
  obtain ⟨a,s⟩ := p.stays e m i
  exact ⟨a,fun j => (s j).trans_eq (diam (tag e m) j)⟩

end
end Voronoi.PathLengths
