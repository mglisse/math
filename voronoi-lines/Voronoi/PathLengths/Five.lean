import Voronoi.PathLengths.Single

/-!
# Finding five returns at the same end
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

variable (p : Pinned T V E L (length S P₀) Y G) (m₀ : e ∈ E)
variable (tag : P₀ (T.l e).1 (T.l e).2)

include p m₀ tag

theorem five (pg : 100 ≤ G) (many : 9 ≤ n) :
    ∃ a : Bool, ∃ t : Fin 5 ↪o Fin n, ∀ i, TwoScales.Small S (Y e)
      (ShortPairs.length S (T.X (t i) e) (T.l e).1 (T.l e).2) (T.X (t i) e)
        (TwoScales.head a (T.l e).1 (T.l e).2) := by
  choose b h using p.stays e m₀
  obtain ⟨a,t,u⟩ := repeated b (show Fintype.card Bool*4 < n by rw [Fintype.card_bool]; omega)
  refine ⟨!a,t,?_⟩
  intro i
  have z := h (t i) (t i)
  rw [u i,assigned,length,if_pos tag] at z
  have w := (mul_le_mul_of_nonneg_right pg (norm_nonneg _)).trans z
  unfold TwoScales.Small
  rw [dist_eq_norm]
  cases a <;> exact w

theorem grow (lt : i < j) :
    G*ShortPairs.length S (T.X i e) (T.l e).1 (T.l e).2 ≤
      ShortPairs.length S (T.X j e) (T.l e).1 (T.l e).2 := by
  simpa only [assigned,length,if_pos tag] using p.later false e m₀ e m₀ rfl i j lt

end
end Voronoi.PathLengths
