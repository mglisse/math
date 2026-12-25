import Voronoi.DiameterRows.Long

/-!
# The three local tests for a common tag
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

include d₀ com w

theorem common (t : Fin (chosen A+1) ↪o Fin n) (pos : ∀ i, 0 < (t i).val)
    (u : Tag A) (fit : ∀ e ∈ E, ∀ i, Fits A S p T e (t i) u) : ThinAt V E (charge A L) := by
  have k : A.steps ≤ chosen A := Nat.le_add_right _ _
  rcases u with _|⟨r,v⟩
  · have u := A.angular (Nat.le_succ_of_le k) A.enough
      (TurnKeys.field (ShortTurns.input d₀ com) A.reset.size w pos fit)
    exact Log.Cut.Overlap.Thin.mono u (Nat.le_add_right _ _)
  cases r
  · have l : LocalLists.length A.b ≤ chosen A+1 := Nat.le_succ_of_le (Nat.le_add_left _ _)
    have u := PoleRows.sparse d₀ A.high (w.pick t) l (group A d₀ (w.pick t) (u:=v) fit)
    exact Log.Cut.Overlap.Thin.mono u (Nat.le_add_left _ _)
  · obtain ⟨O,h⟩ := box A d₀ (w.pick t) (u:=v) fit
    have f := ResetCore.field d₀ com A.reset (w.pick t) (fun _ m i => (fit _ m i).1) h
    exact Log.Cut.Overlap.Thin.mono (A.angular k le_rfl f) (Nat.le_add_right _ _)

end
end Voronoi.DiameterRows
