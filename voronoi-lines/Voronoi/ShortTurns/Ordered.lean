import Voronoi.ShortTurns.Estimates

/-!
# Resetting to the first row preserves local angular order
-/

namespace Voronoi.ShortTurns

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {γ ξ : ℝ}

variable (d₀ : PoleRows.Region S M p) (com : Breadth.Common S c)
    (s : Setup M c K G γ) (w : Gaps S.M p T V E L K)
include d₀ s w
variable (m₀ : e ∈ E) (l₀ : z ∈ E) (eq : V a e = V a z)
include m₀ l₀ eq

theorem starts (lt : j < i) :
    K*dist (head S T e j) (head S T z j) ≤ 25000*T.rad p e i := by
  have h := w.pos _ m₀ i
  have v := zero_le_one.trans s.size.one
  have t := mul_le_mul_of_nonneg_left (dist_triangle (head S T e j)
    (p (T.C e)) (head S T z j)) v
  have u := mul_le_mul_of_nonneg_left
    (dist_triangle_right (p (T.C e)) (head S T z j) (p (T.C z))) v
  linarith only [t,u,mul_le_mul_of_nonneg_left (distance d₀ w m₀ j) v,
    mul_le_mul_of_nonneg_left (distance d₀ w l₀ j) v,w.later a _ l₀ _ m₀ eq.symm j i lt,
    w.later false _ m₀ _ m₀ rfl j i lt,w.close a _ m₀ _ l₀ eq i,h]

include com in
theorem close (lt : j < i) (low : PoleRows.Narrow S M p T e i) :
    ‖head S T e j-head S T z j‖ ≤ c*angle S T e j i := by
  rw [← dist_eq_norm]
  have z : 0 ≤ angle S T e j i := norm_nonneg _
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le s.size.one)
  linarith only [starts d₀ s w m₀ l₀ eq lt,lower d₀ com s w m₀ lt low,
    mul_le_mul_of_nonneg_right s.close z,mul_nonneg s.size.positive.le z]

include com in
theorem later {u : Fin n} (fi : u < i) (lt : i < j) (low : PoleRows.Narrow S M p T z j) :
    G*angle S T e u i ≤ angle S T z u j := by
  apply le_of_mul_le_mul_left _ s.size.positive
  have v := w.pos _ m₀ i
  have r := mul_pos s.size.positive (zero_lt_one.trans_le s.grow)
  linarith only [mul_le_mul_of_nonneg_left (upper d₀ s w m₀ fi) r.le,
    lower d₀ com s w l₀ (fi.trans lt) low,mul_le_mul_of_nonneg_right s.later v.le,
    w.later a _ m₀ _ l₀ eq i j lt,mul_pos r v]

end
end Voronoi.ShortTurns
