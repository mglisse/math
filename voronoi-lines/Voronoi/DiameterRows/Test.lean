import Voronoi.DiameterRows.Groups

/-!
# A constant number of normal observations inside a fixed box
-/

namespace Voronoi.DiameterRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {γ ξ : ℝ}

variable (A : Scheme d) (d₀ : PoleRows.Region S A.M p) (com : Breadth.Common S A.c)
    (w : Gaps S.M p T V E L A.K)

include d₀ com

/-- Neither the number of copies nor the total number of labels enters
the number of rows needed in a single high box. -/
theorem graph {T : Rows S.label Z (length A)} (g : Gaps S.M p T V E L A.K) :
    ThinAt V E (cost A L) := by
  obtain ⟨f,s⟩ := CoreTable.spaced (le_refl (length A) : 2*slots A ≤ length A)
  have sz : Fintype.card (Tag A) * (chosen A+1) < slots A := Nat.lt_succ_self _
  refine LocalTilt.layers (fun e i => Fits A S p T e (f i))
    (fun e _ i => supply A S p T e (f i)) (Nat.succ_pos _) sz ?_
  intro F sub t u fit
  exact common A d₀ com (g.sub sub) (t.trans f) (s.sub t).1 u fit

theorem test (h L : ℕ) : LocalKeys.Test S.M p h L (length A) (cost A L) A.K :=
  fun _ => graph A d₀ com

end
end Voronoi.DiameterRows
