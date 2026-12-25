import Voronoi.PathLengths.Five

/-!
# After nine pinned observations every edge is of the second kind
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

theorem long (p : Pinned T V E L (length S P₀) Y G) (bot : Soft.Bottom S P₀ K)
    (l : K ≤ G) (pg : 100 ≤ G) (many : 9 ≤ n) (e) (m₀ : e ∈ E) :
    ¬P₀ (T.l e).1 (T.l e).2 := by
  intro tag
  obtain ⟨a,t,u⟩ := five p m₀ tag pg many
  exact single bot l tag (fun i => p.outer e m₀ (t i)) u
    (fun _ _ lt => grow p m₀ tag (t.strictMono lt))

variable (p : Pinned T V E L (length S P₀) Y G) (m₀ : e ∈ E)
variable (tag : ¬P₀ (T.l e).1 (T.l e).2)

include tag in
theorem diam (i : Fin n) : assigned T (length S P₀) i e = S.d (T.X i e) := by
  rw [assigned,length,if_neg tag]

include tag in
theorem first : initial T (length S P₀) e = S.d (T.C e) := by
  rw [initial,length,if_neg tag]

end
end Voronoi.PathLengths
