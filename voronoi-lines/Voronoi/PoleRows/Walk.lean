import Voronoi.PoleRows.Setup

/-!
# A common pole after omitting a bounded number of rows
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

variable (d₀ : Region S M p) (s : Setup d M γ ξ R K b) (w : Gaps S.M p T V E L K)

include w in
theorem grow (large : 1 ≤ K) (steps : Walk V E x k y) (gap : i.val+k < j.val) :
    K*T.rad p x i ≤ T.rad p y j := by
  induction steps generalizing j with
  | start m =>
    exact w.later false _ m _ m rfl _ _ (show i < j from gap)
  | @next n y z a t same m ih =>
    let l : Fin _ := (⟨i.val+n+1,lt_trans gap j.isLt⟩ : Fin _)
    have low : i.val+n < l.val := Nat.lt_succ_self _
    have high : l < j := gap
    exact (ih low).trans ((le_mul_of_one_le_left (w.pos y t.last l).le large).trans
      (w.later a _ t.last _ m same _ _ high))

include d₀ w in
theorem walk (large : 1 ≤ K) (steps : Walk V E x k y) (gap : k < j.val) :
    K * dist (anchor S T x) (p (T.C y)) ≤ (12000+(k:ℝ))*T.rad p y j := by
  have pos := zero_le_one.trans large
  induction steps generalizing j with
  | start m =>
    let i : Fin _ := (⟨0,lt_trans gap j.isLt⟩ : Fin _)
    have v := w.pos x m i
    have sc : scale S 2 (T.C x) ≤ 4000*T.rad p x i := by
      rw [Rows.rad,dist_comm]
      exact d₀.net.gap _ (w.mem m) _ (w.next m i) (by rwa [dist_comm])
    have u : dist (anchor S T x) (p (T.C x)) ≤ 3*scale S 2 (T.C x) :=
      d₀.net.near _ (w.mem m) _ ((seen w.toMarked).core x m).left
    push_cast
    linarith only [mul_le_mul_of_nonneg_left u pos,mul_le_mul_of_nonneg_left sc pos,
      w.later false _ m _ m rfl i j (show i < j from gap)]
  | @next n y z a t same m ih =>
    let l : Fin _ := (⟨n+1,lt_trans gap j.isLt⟩ : Fin _)
    have low : n < l.val := Nat.lt_succ_self _
    have high : l < j := gap
    have u := (le_mul_of_one_le_left (w.pos y t.last l).le large).trans
      (w.later a _ t.last _ m same _ _ high)
    have c := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 12000+(n:ℝ))
    refine (mul_le_mul_of_nonneg_left (dist_triangle _ (p (T.C y)) _) pos).trans ?_
    push_cast
    have f := w.close a _ m _ t.last same.symm j
    rw [dist_comm] at f
    linarith only [ih low,c,f]

end
end Voronoi.PoleRows
