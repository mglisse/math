import Voronoi.Chords.Determinant

/-!
# The invariant at a small endpoint in case II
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

namespace HighRow
variable (p : HighRow S c B A i j k x y)
include p

theorem error (h : z ∈ i) (d : x ≠ z) :
    slope S x z * |inner ℝ (ray S x z) (view S i)| ≤ c/10*aperture S i := by
  have b : 1000000*slope S x z*S.d i ≤ c*arm S x z := by
    have t : c^7 ≤ c^5 := pow_le_pow_of_le_one p.size.pc.le p.size.cap (by decide)
    linarith only [p.tiny_slope h d,mul_le_mul_of_nonneg_right t p.start.first.pw.le,
      mul_le_mul_of_nonneg_left (p.arm_lower h d) p.size.pc.le,
      mul_le_mul_of_nonneg_left p.order (p.partner h d).ps.le,mul_pos (p.partner h d).ps p.start.first.pd]
  have a := (le_div_iff₀ (p.arm_pos h d)).mp (p.start.first.ray_at h (p.arm_pos h d))
  apply le_of_mul_le_mul_right _ (p.arm_pos h d)
  unfold mass at a
  linarith only [mul_le_mul_of_nonneg_left a (p.partner h d).ps.le,
    mul_le_mul_of_nonneg_right b p.start.first.ap.le]

theorem det (h : z ∈ i) (d : x ≠ z) :
    c*aperture S i ≤ |triple (S.L x).u (ray S x z) (S.L z).u| ∧
    |triple (S.L x).u (ray S x z) (S.L z).u| ≤ 500*aperture S i := by
  have m := p.partner h d
  have r := ray_perp S (p.arm_pos h d)
  have a := (p.all z h d).1.cap
  have v := p.error h d
  refine det_estimate (S.L x).unit (ray_unit _ (p.arm_pos h d)) (S.L z).unit m.unit
    ((real_inner_comm _ _).trans (ray_orth _ (p.arm_pos h d))) (r.trans a) m.small
    ((mul_le_mul_of_nonneg_right r (abs_nonneg _)).trans v) ?_ ?_ m.large (m.projection h)
    p.size.pc p.size.cap m.ap
  · have s := m.small
    unfold aim at s
    linarith only [s,m.angle,a]
  apply le_of_mul_le_mul_left _ (p.partner h d).ps
  linarith only [v,m.angle,m.ps]

theorem bounds (h : z ∈ i) (d : x ≠ z) :
    c^5*width S x y*aperture S i/100000000000000 ≤ volume S x z ∧
    volume S x z ≤ 500*B*width S x y*aperture S i := by
  obtain ⟨l,r⟩ := p.det h d
  rw [volume_leg (p.arm_pos h d)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left l (p.arm_pos h d).le,
      mul_le_mul_of_nonneg_right (p.arm_lower h d) (mul_pos p.size.pc p.start.first.ap).le]
  exact (mul_le_mul_of_nonneg_left r (p.arm_pos h d).le).trans (by
    linarith only [mul_le_mul_of_nonneg_right (p.all z h d).2 p.start.first.ap.le])

theorem fits (l : 50000000000000000*B ≤ c^5*K) : Fits K (volume S) i x := by
  have pc := p.size.pc
  have pw := p.start.first.pw
  have ap := p.start.first.ap
  refine ⟨c^5*width S x y*aperture S i/100000000000000,by positivity,?_⟩
  intro z h d
  refine ⟨(p.bounds h d).1,(p.bounds h d).2.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_right l (mul_pos pw ap).le]

end HighRow

end
end Voronoi.Chords
