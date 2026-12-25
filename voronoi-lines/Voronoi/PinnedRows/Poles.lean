import Voronoi.PinnedRows.Origins

/-!
# The error from choosing one polar direction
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

theorem walk_poles (s : Walk V E x k y) (gap : i.val+k < l.val) :
    G*‖normalAt T l x-normalAt T l y‖ ≤ (k:ℝ)*2*K*slope T i x := by
  induction s with
  | start => simp
  | @next k y z a t same m ih =>
    let j : Fin n := ⟨i.val+k+1,lt_trans gap l.isLt⟩
    have d := p.walk_fall t (j:=j) (i:=i) (Nat.lt_succ_self _)
    have r := p.ring.short t.last m same (show j < l from gap)
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left
      (norm_sub_le_norm_sub_add_norm_sub (normalAt T l x)
        (normalAt T l y) (normalAt T l z)) p.pg.le,
      ih (by omega),mul_le_mul_of_nonneg_left d p.pk.le,mul_le_mul_of_nonneg_left r p.pg.le]

end Fan

end
end Voronoi.PinnedRows
