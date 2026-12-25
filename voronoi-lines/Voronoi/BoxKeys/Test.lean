import Voronoi.BoxKeys.Signed

/-!
# Outer test without any restrictions on the line directions
-/

namespace Voronoi.BoxKeys

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys KeyNet Tier GraphCopies PlaneCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

def length (d m k h : ℕ) := k * SlabWalk.required d m h + 1
def cost (d m k L h : ℕ) :=
  LocalTilt.price (length d m k h) k ((L+1)^2 * PlaneCopies.price d m h)

/-- Select a direction for every box displacement. The selection
requires no orientation or common cap of line directions. -/
theorem test (r : Boxes S D p) (k₀ : 1000000 ≤ K) (N : Synchrony.Net k)
    (paths : LinearSlice.Paths m) (h L : ℕ) :
    LocalKeys.Test S.M p h L (length d m k h) (cost d m k L h) K := by
  intro Z β _ V E T size w
  have sz : Fintype.card (Fin k) * SlabWalk.required d m h < length d m k h := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self _
  have g : ThinAt V E (LocalTilt.price (length d m k h)
      (Fintype.card (Fin k)) ((L+1)^2 * PlaneCopies.price d m h)) := by
    refine LocalTilt.layers (fun e i a => Reads (N.dir a) (shift (S:=S) p T e i))
      (fun e _ i => N.sees _) (SlabWalk.required_pos d m h) sz ?_
    intro F sub t a fit
    exact steps r k₀ (N.bound a) ((w.sub sub).pick t) fit size paths le_rfl
  rwa [Fintype.card_fin] at g

end
end Voronoi.BoxKeys
