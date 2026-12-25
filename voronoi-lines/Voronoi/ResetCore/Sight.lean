import Voronoi.ResetCore.Table

/-!
# The two tested contacts determine the size of the box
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

theorem far (m : e ∈ E) (i : Fin n) :
    BoxAngles.Far (S.inUnits O one_pos) (T.X 0 e) (T.X i.succ e) (T.l e).1 (T.l e).2 γ c := by
  have b := seen w.toMarked O
  have h := TurnKeys.seen w.toMarked
  have y := S.positive_r _ (w.next m i.succ)
  have f := forced d₀ com s w m (Fin.succ_pos i) (low _ m _)
  have pos : 0 < angle S T e 0 i.succ :=
    pos_of_mul_pos_right (zero_lt_one.trans_le f) (mul_pos (by norm_num) y).le
  have eq : BoxAngles.turn (S.inUnits O one_pos) (T.X 0 e) (T.X i.succ e) (T.l e).1 =
      angle S T e 0 i.succ := turn e i
  have q (j : Fin (n+1)) (l : S.label) (a : l = (T.l e).1 ∨ l = (T.l e).2) :
      ‖(S.inUnits O one_pos).Q (T.X j e) l‖ ≤ 201*γ := by
    rw [Bundle.translated_foot,← dist_eq_norm]
    exact box _ m _ l a
  refine ⟨b.core e m,b.outer e m i,eq.symm ▸ pos,?_,?_,s.pos,?_,q _,q _⟩
  · rw [eq]
    exact com _ (w.next m i.succ) _ (h.outer e m i.succ).left _ (w.next m 0) _ (h.outer e m 0).left
  · rw [eq,show (S.inUnits O one_pos).r (T.X i.succ e) = S.r (T.X i.succ e) from div_one _]
    linarith only [s.small,mul_le_mul_of_nonneg_left f s.size.pos.le]
  rw [show (S.inUnits O one_pos).r (T.X 0 e) = S.r (T.X 0 e) from div_one _]
  linarith only [d₀.tall _ (w.next m 0),d₀.big,s.tiny]

end
end Voronoi.ResetCore
