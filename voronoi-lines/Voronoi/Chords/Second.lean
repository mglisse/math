import Voronoi.Chords.Inclination

/-!
# Two later steps force a small direction gap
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

structure HighRow (S : Sample R3 χ) (c B A : ℝ) (i j k : Finset S.label) (x y : S.label) : Prop where
  size : Sizes c B A
  start : HighPair S c i j x y
  stop : HighPair S c j k x y
  full : HighPair S c i k x y
  tiny : Tiny S c i x
  late : Tiny S c j x
  last : Tiny S c k x
  start_gap : 100000000000000000000*S.d i ≤ c^5*S.d j
  gap : 10000000000000000000000000000000000000000*A*S.d j ≤ c^10*S.d k
  trim : 20*B*width S x y ≤ c*S.d i
  all : ∀ z ∈ i, x ≠ z → Partner S c i x z ∧ arm S x z ≤ B*width S x y

namespace HighRow
variable (p : HighRow S c B A i j k x y)
include p

theorem partner (h : z ∈ i) (d : x ≠ z) : Mixed S c i x z := by
  obtain ⟨w,a⟩ := p.all z h d
  exact w.mixed p.start.first p.tiny (by linarith only [a,p.trim])

theorem order : S.d i ≤ S.d j :=
  ordered p.size.pc p.size.cap p.start.first.pd p.start.last.pd p.start.jump

theorem projections (h : z ∈ i) (d : x ≠ z) :
    aim S j z ≤ A*aperture S j ∧ aim S k z ≤ A*aperture S k := by
  obtain ⟨t₀,w⟩ := p.all z h d
  exact ⟨p.size.high p.start t₀ p.late w,p.size.high p.full t₀ p.last w⟩

theorem slope_bound (h : z ∈ i) (d : x ≠ z) :
    c^3*slope S x z*S.d k ≤ 20000*A*width S x y := by
  obtain ⟨a,b⟩ := p.projections h d
  have v := rotation p.stop.first.toPose p.stop.last.toPose d (p.partner h d).turn p.stop.cap
  have s : aim S j x ≤ A*aperture S j := (p.stop.first.projection
    p.stop.first.hit.left).trans (mul_le_mul_of_nonneg_right
      (by linarith only [p.size.ample]) p.stop.first.ap.le)
  have t : aim S k x ≤ A*aperture S k := (p.stop.last.projection
    p.stop.last.hit.left).trans (mul_le_mul_of_nonneg_right
      (by linarith only [p.size.ample]) p.stop.last.ap.le)
  have n : c*(slope S x z*change S j k) ≤ 20000*A*aperture S k := by
    have e : slope S x z*change S j k ≤
        32*A*(aperture S j+aperture S k) := by
      linarith only [v,s,t,a,b]
    linarith only [mul_le_mul_of_nonneg_left e p.size.pc.le,
      mul_le_mul_of_nonneg_left p.stop.early p.size.pa.le,
      mul_le_mul_of_nonneg_right p.size.cap (mul_pos p.size.pa p.stop.last.ap).le,
      mul_pos p.size.pa p.stop.last.ap]
  apply le_of_mul_le_mul_right _ p.stop.last.ap
  have l := mul_le_mul_of_nonneg_left p.stop.turns.1
    (mul_nonneg p.size.pc.le (slope_nonneg S x z))
  unfold mass at l
  linarith only [l,mul_le_mul_of_nonneg_right n p.stop.first.pw.le]

theorem tiny_slope (h : z ∈ i) (d : x ≠ z) :
    100000000000000000000000000000000000*slope S x z*S.d j ≤ c^7*width S x y := by
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos p.size.pc 3) p.stop.last.pd)
  linarith only [mul_le_mul_of_nonneg_right (p.slope_bound h d) p.stop.first.pd.le,
    mul_le_mul_of_nonneg_right p.gap p.start.first.pw.le,
    mul_pos p.size.pa (mul_pos p.stop.first.pd p.start.first.pw)]

end HighRow

end
end Voronoi.Chords
