import Voronoi.PathLengths.Long

/-!
# Combining short and long tests on the same graph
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

theorem pairs (bot : Soft.Bottom S P₀ K) (l : K ≤ G) (pg : 100 ≤ G) (many : 9 ≤ n)
    (r₀ : H ≤ G) (enough : b ≤ n)
    (t : NamedPrice.ForPairs S name (fun e => ¬P₀ e.1 e.2) H h L b J) :
    PathMoves.Test S name (length S P₀) G h L n J := by
  intro Z β _ V E T Y sz sync p
  have tag := long p bot l pg many
  have q := series p tag (by linarith only [pg])
  refine t.longer enough sz sync (q.weaken r₀) ?_ tag
  intro e m i
  obtain ⟨a,u⟩ := trapped p tag e m i
  exact ⟨a,fun j => (mul_le_mul_of_nonneg_right r₀ (norm_nonneg _)).trans (u j)⟩

def gap (K H : ℝ) := max (max 100 K) H

theorem large (K H : ℝ) : 100 ≤ gap K H := (le_max_left _ _).trans (le_max_left _ _)

end
end Voronoi.PathLengths
