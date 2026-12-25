import Voronoi.RadialKeys.Distances

/-!
# Long displacements force both contacts to move
-/

namespace Voronoi.RadialKeys

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ} {Y : Z → R3}
variable {B η ε C : ℝ} {T' : CoreTable.Table S Z n}

variable (key : Keys S w η B p) (g : 1 ≤ G) (s : 1000*B*G ≤ K)
    (r : Gaps S.M p T V E L K)
include key g s r

theorem long (h : 1 ≤ ε*G)
    (u : ∀ e ∈ E, ∀ i, ∀ x ∈ T.X i e, T.rad p e i ≤ 2*‖S.Q (T.X i e) x-anchor p T e‖) :
    RadialMoves.Moves (table S T) V E L (anchor p T) ε := by
  have v := seen r.toMarked
  have b (e) (m : e ∈ E) (i) (o) :
      T.rad p e i ≤ 2*RadialMoves.step (table S T) (anchor p T) i e o :=
    u _ m i _ (StationWalks.touched v m i o)
  refine ⟨v,?_,?_⟩
  · intro e m i o
    linarith only [b _ m i o,r.pos _ m i]
  intro a e m z l eq i j lt o y
  have d := r.pos _ m i
  have c := jump key.large s g
  have fg : 0 < 1000*G := by linarith only [g]
  have low := mul_le_mul_of_nonneg_right c.1 d.le
  have q : 0 < RadialMoves.step (table S T) (anchor p T) j z y := by
    linarith only [b _ l j y,r.pos _ l j]
  have cap : ‖contact (table S T) i e o-anchor p T z‖ + S.d (T.X i e) ≤
      (3*w (T.X i e) + T.rad p e i) + ‖anchor p T e-anchor p T z‖ := by
    refine (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (anchor p T e) _)
      (key.high _ (r.next m i))).trans ?_
    have t : ‖contact (table S T) i e o-anchor p T e‖ ≤ 2*w (T.X i e) + T.rad p e i :=
      upper key r m i (StationWalks.touched v m i o)
    linarith only [t]
  refine (le_add_of_nonneg_right (S.positive_d _ (r.next m i)).le).trans
    (cap.trans (le_of_mul_le_mul_left ?_ fg))
  linarith only [prior key g s r m l eq lt,anchors key g s r m l eq i,
    r.later _ _ m _ l eq _ _ lt,low,b _ l j y,mul_le_mul_of_nonneg_right h q.le,
    q,mul_le_mul_of_nonneg_right g d.le,d]

end
end Voronoi.RadialKeys
