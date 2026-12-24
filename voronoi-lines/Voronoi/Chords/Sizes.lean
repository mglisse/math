import Voronoi.Chords.Partner

/-!
# The scale of the later station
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

/-- The order is to fix c from the contact separation, B for the
long-offset test, and A for the estimates on a later view. -/
structure Sizes (c B A : ℝ) : Prop where
  pc : 0 < c
  cap : c ≤ 1
  one : 1 ≤ B
  long : 1000000000000000 ≤ c^3*B
  big : 10000000*B ≤ c*A

namespace Sizes
variable (p : Sizes c B A)
include p

theorem pb : 0 < B := one_pos.trans_le p.one

theorem pa : 0 < A := pos_of_mul_pos_right
  (lt_of_lt_of_le (mul_pos (by norm_num) p.pb) p.big) p.pc.le

theorem ample : 10000000 ≤ A :=
  le_trans (by linarith only [p.one]) (p.big.trans (mul_le_of_le_one_left p.pa.le p.cap))

theorem large : 1 ≤ A := by linarith only [p.ample]

theorem low (s : LowPair S c i j x y x) (t₀ : Partner S c i x z)
    (a : Tiny S c j x) (l : arm S x z ≤ B*slope S x y*S.d i) :
    aim S j z ≤ A*aperture S j := by
  refine t₀.bound s.first s.last a s.jump p.one p.big s.back.1 ?_
  have r : arm S x z*change S i j ≤ 20000*B*mass S i := by
    have d : 0 ≤ change S i j := norm_nonneg _
    unfold mass
    linarith only [mul_le_mul_of_nonneg_right l d,
      mul_le_mul_of_nonneg_left s.turns.2 (mul_pos p.pb s.first.pd).le]
  linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg c),
    mul_le_mul_of_nonneg_left s.back.1 p.pb.le,mul_pos p.pb s.last.ma]

theorem high (s : HighPair S c i j x y) (t₀ : Partner S c i x z)
    (a : Tiny S c j x) (l : arm S x z ≤ B*width S x y) :
    aim S j z ≤ A*aperture S j := by
  refine t₀.bound s.first s.last a s.jump p.one p.big ?_ ?_
  · linarith only [s.increasing,mul_le_mul_of_nonneg_right s.first.unit_sq s.first.ma.le,s.last.ma]
  have r : arm S x z*change S i j ≤ 2000000*B*mass S j := by
    have d : 0 ≤ change S i j := norm_nonneg _
    linarith only [mul_le_mul_of_nonneg_right l d,mul_le_mul_of_nonneg_left s.turns.2 p.pb.le]
  linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg c),
    mul_le_mul_of_nonneg_right s.first.unit_sq (mul_pos p.pb s.last.ma).le,mul_pos p.pb s.last.ma]

end Sizes

end
end Voronoi.Chords
