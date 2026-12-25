import Voronoi.PoleRows.Pole

/-!
# Reading rows backwards gives large gaps in height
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
include d₀ s w

theorem radius (steps : Walk V E x 4 y) (gap : i.val+4 < j.val)
    (low : Narrow S M p T y j) :
    8*R*S.r (T.X j y) ≤ S.r (T.X i x) := by
  have v := w.pos _ steps.root i
  have a : Travel.scale S 2 (T.X i x) ≤ 4000*T.rad p x i :=
    d₀.net.gap _ (w.next steps.root i) _ (w.mem steps.root) v
  have pr := zero_lt_one.trans_le s.vertical.rise
  have pm := zero_lt_one.trans_le d₀.positive
  have h : 8*R * Travel.scale S 2 (T.X i x) ≤ Travel.scale S 2 (T.X j y) := by
    apply le_of_mul_le_mul_left _ pm
    unfold Narrow at low
    linarith only [mul_le_mul_of_nonneg_left a (mul_pos pm pr).le,
      mul_le_mul_of_nonneg_right s.height v.le,grow w s.gap steps gap,low]
  unfold Travel.scale at h
  rw [← mul_div_assoc,div_le_div_iff₀ (S.positive_r _ (w.next steps.root i))
    (S.positive_r _ (w.next steps.last j))] at h
  linarith only [h]

theorem height (steps : Walk V E x 4 y) (gap : i.val+4 < j.val)
    (low : Narrow S M p T y j)
    (u : PoleShift.Close S (T.X i x) N (bound M)) (v : PoleShift.Close S (T.X j y) N (bound M)) :
    R*S.Z N (T.X j y) < S.Z N (T.X i x) := by
  have pr := zero_lt_one.trans_le s.vertical.rise
  have h := radius d₀ s w steps gap low
  linarith only [h,u.lower,mul_le_mul_of_nonneg_left v.upper pr.le,
    mul_pos pr (S.positive_r _ v.mem)]

end
end Voronoi.PoleRows
