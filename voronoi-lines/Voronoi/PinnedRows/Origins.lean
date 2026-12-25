import Voronoi.PinnedRows.Walk

/-!
# The error from choosing one origin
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

theorem walk_origin (s : Walk V E x k y) (gap : k ≤ i.val) :
    G*‖Y x-Y y‖ ≤ (k:ℝ)*S.d (T.X i x) := by
  induction s with
  | start => simp
  | @next k y z a t same m ih =>
    let j : Fin n := ⟨0,by omega⟩
    have d := p.walk_diam t.flip (i:=j) (j:=i) (by simp [j]; omega)
    have h := le_mul_of_one_le_left (p.diam t.last j).le p.large
    have r := p.close a _ t.last _ m same j
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left
      (norm_sub_le_norm_sub_add_norm_sub (Y x) (Y y) (Y z)) p.pg.le,
      ih (Nat.le_of_succ_le gap),d,h,r]

end Fan

end
end Voronoi.PinnedRows
