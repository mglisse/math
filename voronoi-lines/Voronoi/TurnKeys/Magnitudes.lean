import Voronoi.TurnKeys.Data

/-!
# Sizes needed to resolve one turn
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

namespace Sizes
variable (s : Sizes M c K)
include s

theorem positive : 0 < M := pos_of_mul_pos_right (by linarith only [s.big] : 0 < c*M) s.pos.le

theorem large : 10000 ≤ M :=
  s.big.trans (mul_le_of_le_one_left s.positive.le s.tiny)

theorem gap : M ≤ K := by linarith only [s.large,s.wide]
theorem one : 1 ≤ K := by linarith only [s.large,s.gap]

theorem adjust (r : 0 < R) (h : M * A ≤ 7 * R) (l : R ≤ 2*G) : A ≤ c*G := by
  apply le_of_mul_le_mul_left _ s.positive
  linarith only [h,l,r,mul_le_mul_of_nonneg_right s.big (by linarith only [r,l] : 0 ≤ G)]

theorem pair (r : 0 < R) (h : M * G ≤ M * R + 6*R) (u : M * R ≤ M * G + 6*R) :
    R ≤ 2*G ∧ G ≤ 2*R := by
  have v := mul_le_mul_of_nonneg_right s.large r.le
  constructor <;> apply le_of_mul_le_mul_left _ s.positive <;> linarith only [r,v,h,u]

end Sizes

end
end Voronoi.TurnKeys
