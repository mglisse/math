import Voronoi.Powers.Missing
import Voronoi.Powers.Place
import Voronoi.Soft.Tests

/-!
# Measurements at a triple with one very narrow chord
-/

namespace Voronoi.Tilted

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs Powers

/-- Only one chord is short. Both of the other chords carry a
definite fraction of the full transverse width. -/
structure Data (S : Sample R3 χ) (a t : Finset S.label → ℝ) : Prop
    extends Measurements S a t where
  size3 : ∀ ⦃i⦄, i ∈ S.M → i.card = 3
  some_short : ∀ ⦃i⦄, i ∈ S.M → ∃ x y, S.Hit i x y ∧ ShortAt S i x y
  thick : ∀ ⦃i x y⦄, S.Hit i x y → S.d i ≤ 2*length S i x y →
    a i*S.d i ≤ 18*width S i x y
  tiny : ∀ ⦃i x y⦄, S.Hit i x y → ShortAt S i x y →
    10^16*width S i x y ≤ Bundle.gap (S.L x).u (S.L y).u ^ 2*S.d i
  aligned : ∀ ⦃i x y⦄, S.Hit i x y → Chords.slope S x y ≤ 1/2
  cap : ∀ ⦃i j x⦄, i ∈ S.M → j ∈ S.M → x ∈ i → x ∈ j → angle S i j x ≤ 1

/-- Only the number of squarings m is fixed. Each mark may have a
different initial index b. -/
structure Range (S : Sample R3 χ) (a : Finset S.label → ℝ)
    (m : ℕ) (b : Finset S.label → ℕ) : Prop where
  upper : ∀ ⦃i⦄, i ∈ S.M → ceiling (b i)*a i ≤ 2
  lower : ∀ ⦃i⦄, i ∈ S.M → 1 ≤ ceiling (b i+m)*a i
  gap : ∀ ⦃i x y⦄, S.Hit i x y → ShortAt S i x y →
    1 ≤ ceiling (b i+m)*Bundle.gap (S.L x).u (S.L y).u

theorem measured (p : Measurements S a t) (mi : i ∈ S.M) :
    Visits.width S i i = a i*S.d i := by
  obtain ⟨⟨x,l,y,r,w⟩,b⟩ := p.band _ mi
  rw [one_mul] at w
  obtain ⟨u,h,v,k,d⟩ := (Visits.measured (S:=S) i (T:=i) ⟨x,l⟩).1
  exact le_antisymm (d.trans (b _ h _ k)) (w.trans (Visits.upper _ l r))

namespace Data
variable (p : Data S a t)
include p

theorem one (mi : i ∈ S.M) : a i ≤ 1 := by
  apply le_of_mul_le_mul_right _ (S.positive_d _ mi)
  rw [one_mul,← measured p.toMeasurements mi]
  obtain ⟨x,y,l,_⟩ := p.some_short mi
  obtain ⟨u,q,v,b,w⟩ := (Visits.measured (S:=S) i (T:=i) ⟨x,l.left⟩).1
  exact (w.trans (side_le _ _ _ _)).trans (Aspect.span mi q b)

theorem slope (e : S.Hit i x y) :
    Bundle.gap (S.L x).u (S.L y).u = Chords.slope S x y :=
  (symmetry S x y).trans (Soft.gap_eq (p.aligned e))

theorem gap_pos (e : S.Hit i x y) (l : ShortAt S i x y) :
    0 < Chords.slope S x y := by
  rcases (Chords.slope_nonneg S x y).eq_or_lt with z|z
  · have b := p.tiny e l
    rw [p.slope e,← z,zero_pow (by decide : 2 ≠ 0),zero_mul] at b
    have q : 0 < width S i x y := (side_pos e).trans_le (le_max_left ..)
    linarith only [b,q]
  exact z

theorem small (e : S.Hit i x y) (l : ShortAt S i x y) :
    10^14*length S i x y ≤ Chords.slope S x y*S.d i := by
  have b := p.tiny e l
  have d := gap_length e
  rw [p.slope e] at b d
  apply le_of_mul_le_mul_left _ (p.gap_pos e l)
  linarith only [b,d,mul_pos (sq_pos_of_pos (p.gap_pos e l)) (S.positive_d _ e.mem)]

theorem short (e : S.Hit i x y) (l : ShortAt S i x y) :
    16*length S i x y ≤ S.d i := by
  linarith only [p.small e l,mul_le_mul_of_nonneg_right (p.aligned e)
    (S.positive_d _ e.mem).le,length_pos e]

end Data

end
end Voronoi.Tilted
