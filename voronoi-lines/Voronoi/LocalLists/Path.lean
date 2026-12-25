import Voronoi.LocalLists.Range

/-!
# Transferring the local gaps along a walk
-/

namespace Voronoi.LocalLists

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}

theorem walk_gap (q : Valid T V E L K) (steps : Walk V E x k y)
    (gap : i.val+k < j.val) (u v : Bool) : K*T.t x i u ≤ T.t y j v := by
  induction steps generalizing j v with
  | start m =>
    exact q.later false _ m _ m rfl _ _ (show i < j from gap) u v
  | @next n y z a t same m ih =>
    let l : Fin _ := (⟨i.val+n+1,lt_trans gap j.isLt⟩ : Fin _)
    have low : i.val + n < l.val := Nat.lt_succ_self _
    have high : l < j := gap
    exact (ih low false).trans (q.grow t.last m same high false v)

theorem walk_far (q : Valid T V E L (2^k)) (l : ShortCore.Long T E k)
    (steps : Walk V E x 4 y) (gap : i.val+4 < j.val) (u : Bool)
    (small : 1 ≤ η*2^k) : T.t x i u ≤ η*T.D y := by
  have pos := pos_of_mul_pos_left (zero_lt_one.trans_le small) (by positivity)
  have f := (le_mul_of_one_le_left (q.pos _ steps.root i u).le q.large).trans
    (walk_gap q steps gap u false)
  refine f.trans ?_
  have t := mul_le_mul_of_nonneg_left (l _ steps.last j false) pos.le
  rw [← mul_assoc] at t
  exact (le_mul_of_one_le_left (q.pos _ steps.last j false).le small).trans t

end
end Voronoi.LocalLists
