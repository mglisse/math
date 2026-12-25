import Voronoi.ResetCore.Sight

/-!
# All hypotheses of the angular test for short chords
-/

namespace Voronoi.ResetCore

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys ShortTurns
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {γ ξ : ℝ}

variable {T : Rows S.label Z (n+1)}
variable (d₀ : PoleRows.Region S M p) (com : Breadth.Common S c)
    (s : Setup M c K G γ) (w : Gaps S.M p T V E L K)
variable (low : ∀ e ∈ E, ∀ i, PoleRows.Narrow S M p T e i)
    (box : ∀ e ∈ E, ∀ i, ∀ l, l = (T.l e).1 ∨ l = (T.l e).2 → dist (S.Q (T.X i e) l) O ≤ 201*γ)
include d₀ com s w low box

/-- The normals are allowed to be far apart on the scale of the
other two contacts, which play no role in this angular comparison. -/
theorem field : AngularRows.Field (reset S O T) V E L G γ c := by
  refine ⟨seen w.toMarked O,fun _ m i => far d₀ com s w low box m i,?_,?_⟩
  · intro a e m z l eq i
    rw [base,base,turn]
    exact ShortTurns.close d₀ com s w m l eq (Fin.succ_pos i) (low _ m _)
  intro a e m z l eq i j lt
  rw [turn,turn]
  exact ShortTurns.later d₀ com s w m l eq (Fin.succ_pos i) (Fin.succ_lt_succ_iff.mpr lt)
    (low _ l _)

end
end Voronoi.ResetCore
