import Voronoi.PoleRows.Local

/-!
# A long chord supplies the separated pair in the projected mesh
-/

namespace Voronoi.PoleRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys KeyNet PoleShift GraphCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {γ ξ : ℝ}

/-- Data that can be required before a common pole has been chosen. -/
structure Mark (S : Sample R3 (some d)) (p : Finset S.label → R3) (T : Rows S.label Z n)
    (M ξ : ℝ) (O P Q : R3) (e : Z) (i : Fin n) : Prop where
  low : Narrow S M p T e i
  center : dist (PoleRows.center S p T e i) O < ξ/4
  left : dist (S.Q (T.X i e) (T.l e).1) P < ξ/2
  right : dist (S.Q (T.X i e) (T.l e).2) Q < ξ/2

variable (d₀ : Region S M p) (s : Setup d M γ ξ R K b) (w : Gaps S.M p T V E L K)
include d₀ s w

theorem look (steps : Walk V E x 4 y) (gap : 4 < j.val)
    (a : Mark S p T M ξ O P Q y j) :
    HighLists.Look S (T.X j y) (T.l y).1 (T.l y).2 (anchor S T x)
      (Height.h (anchor S T x) O) (Height.h (anchor S T x) P) (Height.h (anchor S T x) Q)
      (4*bound M) ξ :=
  PoleShift.look (high d₀ s w steps gap a.low) (pole d₀ s w steps gap a.low)
    a.center a.left a.right

theorem sep (m : x ∈ E) (gap : 4 < j.val) (low : Narrow S M p T x j)
    (far : 4*γ ≤ ‖S.Q (T.X j x) (T.l x).1-S.Q (T.X j x) (T.l x).2‖) :
    2*γ ≤ ‖Height.h (anchor S T x) (S.Q (T.X j x) (T.l x).1) -
      Height.h (anchor S T x) (S.Q (T.X j x) (T.l x).2)‖ := by
  have v := high d₀ s w ((Walk.start m).long (show 0 ≤ 4 by decide)) gap low
  have r := (seen w.toMarked).outer x m j
  linarith only [v.chord (l:=(T.l x).1) (l':=(T.l x).2) r.left r.right,far]

end
end Voronoi.PoleRows
