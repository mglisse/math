import Voronoi.BoxKeys.Shift

/-!
# A common projection orders both contacts after one change of edge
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

variable (d₀ : Boxes S D p) (k₀ : 1000000 ≤ K) (u₀ : ‖U‖ ≤ 1) (w : Gaps S.M p T V E L K)
    (ok : ∀ e ∈ E, ∀ i, Reads U (shift (S:=S) p T e i))
include d₀ k₀ u₀ w ok

theorem across (l₀ : e ∈ E) (m₀ : z ∈ E) (eq : V a e = V a z) (lt : i < j)
    (b t : Bool) :
    inner ℝ (contact (table S T) i e b) U < inner ℝ (contact (table S T) j z t) U := by
  have v := seen w.toMarked
  have hx := StationWalks.touched v l₀ i b
  have hy := StationWalks.touched v m₀ j t
  have f : D ≤ 4000*T.rad p e i := d₀.gap _ (w.next l₀ i) _ (w.mem l₀) (w.pos _ l₀ i)
  have g : 1000000*T.rad p e i ≤ T.rad p z j :=
    (mul_le_mul_of_nonneg_right k₀ (w.pos _ l₀ i).le).trans (w.later a _ l₀ _ m₀ eq i j lt)
  have v₀ := estimate d₀ w l₀ m₀ eq (by linarith only [k₀]) hx hy
  exact (ok _ m₀ j).order u₀ (by rw [shift_norm]; exact w.pos _ m₀ j)
    (v₀.trans (by rw [shift_norm]; linarith only [g,f,d₀.pos]))

theorem walk (steps : Walk V E x k y) (gap : i.val + k < j.val) (o u : Bool) :
    inner ℝ (contact (table S T) i x o) U < inner ℝ (contact (table S T) j y u) U := by
  induction steps generalizing j u with
  | start m =>
    exact across d₀ k₀ u₀ w ok (a:=false) m m rfl (show i < j from gap) o u
  | @next n y z a t same m ih =>
    let l : Fin _ := (⟨i.val+n+1,lt_trans gap j.isLt⟩ : Fin _)
    have low : i.val + n < l.val := Nat.lt_succ_self _
    have high : l < j := gap
    exact (ih low false).trans (across d₀ k₀ u₀ w ok t.last m same high false u)

end
end Voronoi.BoxKeys
