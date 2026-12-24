import Voronoi.Chords.Sizes

/-!
# Every partner has a comparable direction gap in case I
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

/-- All the partners of the small endpoint have short relative offsets
on the selected step. -/
structure LowRow (S : Sample R3 χ) (c B A : ℝ) (i j : Finset S.label) (x y : S.label) : Prop
    extends LowPair S c i j x y x where
  size : Sizes c B A
  tiny : Tiny S c i x
  late : Tiny S c j x
  grow : 100000*A*S.d i ≤ c^3*S.d j
  trim : 20*B*slope S x y ≤ c
  all : ∀ z ∈ i, x ≠ z → Partner S c i x z ∧ arm S x z ≤ B*slope S x y*S.d i

namespace LowRow
variable (p : LowRow S c B A i j x y)
include p

theorem small : A*aperture S j ≤ c*aperture S i := by
  apply le_of_mul_le_mul_left _ p.first.pd
  have l := mul_le_mul_of_nonneg_left p.forward.1 p.first.pc.le
  unfold mass at l
  linarith only [mul_le_mul_of_nonneg_right p.grow p.last.ap.le,l,
    mul_pos p.size.pa (mul_pos p.last.ap p.first.pd)]

theorem incident (h : z ∈ i) (d : x ≠ z) :
    c*slope S x y ≤ 20000*slope S x z ∧
    c*slope S x z ≤ 20000*slope S x y := by
  obtain ⟨w,l⟩ := p.all z h d
  have t := p.size.low p.toLowPair w p.late l
  have m := w.mixed p.first p.tiny (by
    linarith only [l,mul_le_mul_of_nonneg_right p.trim p.first.pd.le])
  have g : aim S j z ≤ c*aperture S i := t.trans p.small
  have b : c*aperture S i ≤ slope S x z * change S i j := by
    have r : aim S i z ≤ aim S i x + aim S j z + aim S j x + slope S x z * change S i j :=
      travel_angle S i j z x
    linarith only [m.large,r,g,p.first.small,p.last.small,p.smaller,
      mul_le_mul_of_nonneg_right p.first.cap p.last.ap.le,p.last.ap]
  have e : slope S x z * change S i j ≤ 20000*aperture S i := by
    linarith only [rotation p.first.toPose p.last.toPose d m.turn p.cap,
      p.first.projection p.first.hit.left,p.first.projection h,p.last.projection p.last.hit.left,
      g,p.smaller,mul_le_mul_of_nonneg_right p.first.cap p.first.ap.le,p.first.ap]
  constructor
  · apply le_of_mul_le_mul_right _ p.first.ap
    linarith only [mul_le_mul_of_nonneg_left b p.first.ps.le,
      mul_le_mul_of_nonneg_left p.turns.2 m.ps.le]
  apply le_of_mul_le_mul_right _ p.first.ap
  linarith only [mul_le_mul_of_nonneg_left p.turns.1 m.ps.le,
    mul_le_mul_of_nonneg_left e p.first.ps.le]

theorem fits (l : 400000000 ≤ c^2*K) : Fits K (slope S) i x := by
  refine ⟨c*slope S x y / 20000,div_pos (mul_pos p.first.pc p.first.ps) (by norm_num),?_⟩
  intro z h d
  obtain ⟨a,b⟩ := p.incident h d
  refine ⟨by linarith only [a],?_⟩
  apply le_of_mul_le_mul_left _ p.first.pc
  linarith only [b,mul_le_mul_of_nonneg_right l p.first.ps.le]

end LowRow

end
end Voronoi.Chords
