import Voronoi.ShortTurns.Ordered
import Voronoi.Bundle.Stretch
import Voronoi.Guard.Cap

/-!
# Use the first selected observation as the new core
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

def reset (S : Sample R3 (some d)) (O : R3) (T : Rows S.label Z (n+1)) :
    CoreTable.Table (S.inUnits O one_pos) Z n :=
  ⟨T.l,T.X 0,fun i => T.X i.succ⟩

theorem seen (u : Marked S.M T V E L) (O : R3) :
    PlaneCopies.Seen (reset S O T) V E L := by
  have v := TurnKeys.seen u
  refine ⟨v.copies,?_,?_⟩
  · intro e m
    have h := v.outer e m 0
    exact ⟨h.mem,h.left,h.right,h.ne⟩
  intro e m i
  have h := v.outer e m i.succ
  exact ⟨h.mem,h.left,h.right,h.ne⟩

theorem base (e : Z) :
    (reset S O T).N e false = head S T e 0 :=
  Guard.normal_shift S O _ _

theorem turn (e : Z) (i : Fin n) :
    AngularRows.angle (reset S O T) e i = angle S T e 0 i.succ := by
  change ‖normal (S.inUnits O one_pos) (T.X i.succ e) (T.l e).1 -
    normal (S.inUnits O one_pos) (T.X 0 e) (T.l e).1‖ = _
  rw [Guard.normal_shift,Guard.normal_shift]
  rfl

end
end Voronoi.ResetCore
