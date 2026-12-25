import Voronoi.TurnKeys.Estimates

/-!
# The two starting normals and the contact box resolve a wide turn
-/

namespace Voronoi.TurnKeys

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

variable (d₀ : Input S D c p) (s : Sizes M c K) (w : Gaps S.M p T V E L K)
include d₀ s w

theorem close (l : e ∈ E) (m : z ∈ E) (eq : V a e = V a z) (u : 0 < i.val)
    (v : Wide S D M p T e i) :
    ‖normal S (T.C e) (T.l e).1-normal S (T.C z) (T.l z).1‖ ≤
      c * AngularRows.angle (table S T) e i := by
  rw [← dist_eq_norm]
  refine s.adjust (w.pos _ l i) ?_ (compare d₀ s w l u v).1
  refine (mul_le_mul_of_nonneg_left (dist_triangle_right _ _ (p (T.C e))) s.positive.le).trans ?_
  linarith only [own d₀ s w l u,origin d₀ s w l m eq u]

theorem far (l : e ∈ E) (u : 0 < i.val) (v : Wide S D M p T e i) :
    BoxAngles.Far S (T.C e) (T.X i e) (T.l e).1 (T.l e).2 D c := by
  have b := seen w.toMarked
  have r := S.positive_r _ (w.next l i)
  have f : T.rad p e i ≤ 2*BoxAngles.turn S (T.C e) (T.X i e) (T.l e).1 :=
    (compare d₀ s w l u v).1
  refine ⟨b.core _ l,b.outer _ l i,by linarith only [w.pos _ l i,f],
    d₀.common _ (w.next l i) _ (b.outer _ l i).left _ (w.mem l) _ (b.core _ l).left,
    ?_,d₀.pos,d₀.large _ (w.mem l),
    fun _ e => d₀.box _ (w.mem l) _ ((b.core _ l).mem_of e),
    fun _ e => d₀.box _ (w.next l i) _ ((b.outer _ l i).mem_of e)⟩
  unfold Wide Travel.scale at v
  rw [← mul_div_assoc,div_le_iff₀ r] at v
  linarith only [mul_le_mul_of_nonneg_left v s.pos.le,
    mul_le_mul_of_nonneg_right f (mul_pos s.pos r).le,
    mul_le_mul_of_nonneg_right s.big d₀.pos.le,d₀.pos]

end
end Voronoi.TurnKeys
