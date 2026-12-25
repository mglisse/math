import Voronoi.TravelBands.Range

/-!
# Converting radius intervals to disjoint distance ranges
-/

namespace Voronoi.TravelBands

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed Synchrony OffsetWalks Opposed
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h : ℕ} {T A : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {i j : Fin n} {R : Ribbon.Rows S F n}
variable {B : ℕ} {k : Edges F} {V : Motion χ} {s : Fin b → Fin n}
variable {L H : Fin b → ℝ}

def low (c : ℝ) (L : Fin b → ℝ) (t : Fin b) := L t*c/32
def high (c : ℝ) (H : Fin b → ℝ) (t : Fin b) := 20*(H t*c)

theorem ordered (v : Range S R i A s L H) {c : ℝ} (p : 0 < c) (t) :
    0 ≤ low c L t ∧ low c L t ≤ high c H t := by
  have g := mul_pos (v.lo t) p
  have z := mul_le_mul_of_nonneg_right (v.fit t) p.le
  unfold low high
  constructor <;> linarith only [g,z]

theorem gap (v : Range S R i A s L H) {c : ℝ} (p : 0 < c) {t u} (l : t < u) :
    100 * high c H t < low c L u := by
  unfold low high
  linarith only [mul_le_mul_of_nonneg_right (v.gap l) p.le,mul_pos (v.lo u) p]

end
end Voronoi.TravelBands
