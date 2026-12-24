import Voronoi.Chords.Flux

/-!
# Direction gaps at a common large endpoint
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

def Jump (c d D : ℝ) := 1000000000*d ≤ c^3*D

structure LowPair (S : Sample R3 χ) (c : ℝ) (i j : Finset S.label) (x y u : S.label) : Prop where
  first : Mixed S c i x y
  last : Mixed S c j u y
  cap : change S i j ≤ 1
  jump : Jump c (S.d i) (S.d j)
  left : ‖(S.L x).p‖ ≤ S.d j
  right : ‖(S.L u).p‖ ≤ S.d i
  a : Low S c x y i
  b : Low S c x y j
  e : Low S c u y i
  f : Low S c u y j

namespace LowPair
variable (p : LowPair S c i j x y u)
include p

theorem forward : c^2*mass S j ≤ 10000*mass S i ∧ aim S i u ≤ 400*aperture S i :=
  p.first.pressure p.last p.cap p.e p.f p.right

theorem back : c^2*mass S i ≤ 10000*mass S j ∧ aim S j x ≤ 400*aperture S j :=
  p.last.pressure p.first ((change_symm _ _ _).le.trans p.cap) p.b p.a p.left

theorem smaller : 1000*aperture S j ≤ c*aperture S i := by
  apply le_of_mul_le_mul_left _ p.first.pd
  have l := mul_le_mul_of_nonneg_left p.forward.1 p.first.pc.le
  unfold mass at l
  have s : 1000000000*S.d i ≤ c^3*S.d j := p.jump
  linarith only [mul_le_mul_of_nonneg_right s p.last.ap.le,l,mul_pos p.first.pc (mul_pos p.first.pd p.first.ap)]

theorem turns :
    c*aperture S i ≤ slope S x y * change S i j ∧
    slope S u y * change S i j ≤ 20000*aperture S i := by
  constructor
  · have w : aim S i y ≤ aim S i x + aim S j y + aim S j x + slope S x y * change S i j :=
      travel_angle S i j y x
    linarith only [w,p.first.small,p.first.large,p.last.projection p.last.hit.right,
      p.back.2,p.smaller,p.last.ap]
  linarith only [p.first.slope_turn p.last p.cap,p.forward.2,p.smaller,
    mul_le_mul_of_nonneg_right p.first.cap p.first.ap.le,p.first.ap]

theorem gaps : slope S u y ≤ (20000/c) * slope S x y := by
  apply le_of_mul_le_mul_right _ p.first.ap
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ p.first.pc]
  linarith only [mul_le_mul_of_nonneg_left p.turns.1 p.last.ps.le,
    mul_le_mul_of_nonneg_left p.turns.2 p.first.ps.le]

end LowPair

end
end Voronoi.Chords
