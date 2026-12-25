import Voronoi.WideRows.Lower

/-!
# A skipped row converts gain to radial separation
-/

namespace Voronoi.WideRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ} {Y : Z → R3}
variable {B η ε C : ℝ} {T' : CoreTable.Table S Z n}

theorem moves (r : RadialKeys.Series T' V E L w Y G)
    (gain : Gain T' E w Y A) (pa : 0 < A) (pg : 1 ≤ G) (s : 4000*A ≤ ε*G)
    (f : CoreTable.Spaced t) : RadialMoves.Moves (T'.pick t) V E L Y ε := by
  refine ⟨r.toSeen.pick t,?_,?_⟩
  · intro e l i a
    exact positive (i:=t i) r gain pa l (f.1 i) (StationWalks.touched r.toSeen l (t i) a)
  intro a e l z m eq i j lt o y
  have v := upper r pg l m eq (t i) (StationWalks.touched r.toSeen l (t i) o)
  refine (le_add_of_nonneg_right (S.positive_d _ (r.outer _ l (t i)).mem).le).trans (v.trans ?_)
  have u := StationWalks.touched r.toSeen m (t j) y
  have b := lower r gain l m eq (f.2 lt) u
  have q : 0 ≤ RadialMoves.step (T'.pick t) Y j z y := norm_nonneg _
  have g : G*w (T'.X (t i) e) ≤ A*RadialMoves.step (T'.pick t) Y j z y := b
  refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le pg)
  linarith only [g,mul_le_mul_of_nonneg_right s q,mul_nonneg pa.le q]

theorem gain_of (r : RadialKeys.Series T' V E L S.d Y G)
    (h : 2 ≤ G) (v : ∀ e ∈ E, ∀ i j, ‖view S (Y e) (T'.X i e)-view S (Y e) (T'.X j e)‖ < 1/16) :
    Gain T' E S.d Y 4 := by
  intro e m i j lt x l
  have u := (mul_le_mul_of_nonneg_right h (r.pos m i).le).trans (r.later false _ m _ m rfl _ _ lt)
  have w := advance (r.outer _ m i).mem (r.outer _ m j).mem u (v _ m i j) l
  linarith only [w]

end
end Voronoi.WideRows
