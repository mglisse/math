import Voronoi.PinnedRows.Distance

/-!
# Comparing scales along a short walk
-/

namespace Voronoi.PinnedRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}

namespace Fan
variable (p : Fan T V E L Y K G)
include p

theorem walk_diam (s : Walk V E x k y) (gap : i.val+k < j.val) :
    G*S.d (T.X i x) ≤ S.d (T.X j y) := by
  induction s generalizing j with
  | start m =>
    exact p.later false _ m _ m rfl _ _ (show i < j from gap)
  | @next k y z a t same m ih =>
    let l : Fin n := ⟨i.val+k+1,lt_trans gap j.isLt⟩
    have low : i.val + k < l.val := Nat.lt_succ_self _
    have high : l < j := gap
    exact (ih low).trans (p.grow t.last m same high)

theorem walk_fall (s : Walk V E x k y) (gap : i.val+k < j.val) :
    G*slope T j y ≤ slope T i x := by
  induction s generalizing j with
  | start m =>
    exact p.drop false _ m _ m rfl _ _ (show i < j from gap)
  | @next k y z a t same m ih =>
    let l : Fin n := ⟨i.val+k+1,lt_trans gap j.isLt⟩
    have low : i.val + k < l.val := Nat.lt_succ_self _
    have high : l < j := gap
    exact (mul_le_mul_of_nonneg_left (p.fall t.last m same high) p.pg.le).trans (ih low)

end Fan

end
end Voronoi.PinnedRows
