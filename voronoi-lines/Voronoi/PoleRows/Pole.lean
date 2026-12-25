import Voronoi.PoleRows.Walk

/-!
# Changing to the common pole moves each offset by less than the mesh precision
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
theorem unit (a : x ∈ E) : ‖anchor S T x‖ = 1 :=
  norm_normal (w.mem a) ((seen w.toMarked).core x a).left

theorem turn (m : I ∈ S.M) (low : A ≤ M*scale S 2 I) : S.r I*A ≤ 2*M := by
  unfold Travel.scale at low
  rw [← mul_div_assoc,le_div_iff₀ (S.positive_r _ m)] at low
  linarith only [low]

include d₀ s w in
theorem pole (steps : Walk V E x 4 y) (gap : 4 < j.val)
    (low : Narrow S M p T y j) :
    S.r (T.X j y) * dist (p (T.C y)) (anchor S T x) ≤ ξ/4 := by
  have v := walk d₀ w s.gap steps gap
  norm_num at v
  have q := S.positive_r _ (w.next steps.last j)
  rw [dist_comm]
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le s.gap)
  linarith only [s.pole,zero_lt_one.trans_le d₀.positive,
    mul_le_mul_of_nonneg_left v q.le,turn (w.next steps.last j) low]

end
end Voronoi.PoleRows
