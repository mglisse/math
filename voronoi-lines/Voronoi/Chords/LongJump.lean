import Voronoi.Chords.Key

/-!
# Comparing masses without matching directions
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

/-- The factor a can be much smaller than the fixed lower bound c
for the large contact. The two line directions need not fall in
matching boxes across edges. -/
structure Tall (S : Sample R3 χ) (c a θ E : ℝ) (i : Finset S.label) (x y : S.label) : Prop
    extends Thin S a θ E i x y where
  slack : a ≤ c
  strong : 3*c*aperture S i ≤ aim S i y
  opens : 100*a*θ ≤ c*Chords.slope S x y
  fine : Restricted S a θ E i

namespace Tall
variable (p : Tall S c a θ E i x y) (t₀ : Tall S c a θ E j u v)
include p

theorem pos : 0 < c := p.pc.trans_le p.slack

theorem bound : Chords.slope S x y ≤ θ := (norm_sub_rev _ _).le.trans p.slope

include t₀
theorem turn_lower (cap : change S i j ≤ 1) (k : 1 ≤ B)
    (size : mass S j ≤ B*mass S i) (gap : 10000*B*S.d i ≤ a*S.d j) :
    c*aperture S i ≤ Chords.slope S x y*change S i j := by
  obtain ⟨_,l,r⟩ := p.toThin.late t₀.toThin p.fine t₀.fine cap k size gap
  have t : aim S i y ≤ aim S i x + aim S j y + aim S j x +
      Chords.slope S x y*change S i j := travel_angle S i j y x
  linarith only [t,l,r,p.strong,p.small,mul_le_mul_of_nonneg_right p.slack p.ap.le,
    mul_pos p.pos p.ap]

theorem another (cap : change S i j ≤ 1) (l : mass S j ≤ mass S i)
    (gap : 10000*S.d i ≤ a*S.d j) :
    2*a*aperture S i ≤ aim S i u ∨ 2*a*aperture S i ≤ aim S i v := by
  have r := p.turn_lower t₀ cap (B:=1) le_rfl (by simpa using l) (by linarith only [gap])
  obtain ⟨b,_,_⟩ := p.toThin.late t₀.toThin p.fine t₀.fine cap (B:=1) le_rfl
    (by simpa using l) (by linarith only [gap])
  have d : 0 ≤ change S i j := norm_nonneg _
  have small := rotation p.toPose t₀.toPose t₀.hit.ne (t₀.bound.trans t₀.capθ) cap
  have lo : c*aperture S i ≤ θ*change S i j :=
    r.trans (mul_le_mul_of_nonneg_right p.bound d)
  have w : 100*a*aperture S i ≤ Chords.slope S u v*change S i j := by
    apply le_of_mul_le_mul_left _ p.pos
    linarith only [mul_le_mul_of_nonneg_left lo p.pc.le,
      mul_le_mul_of_nonneg_right t₀.opens d]
  by_contra! h
  linarith only [w,small,h.1,h.2,t₀.projection t₀.hit.left,t₀.projection t₀.hit.right,b,
    mul_pos p.pc p.ap]

theorem forward (cap : change S i j ≤ 1) (gap : 10000*S.d i ≤ a*S.d j) :
    mass S i ≤ thinRatio a*mass S j := by
  rcases le_total (mass S i) (mass S j) with l|l
  · exact l.trans (le_mul_of_one_le_left t₀.ma.le (thinRatio_ge p.pc p.cap))
  obtain ⟨z,m,oz,g⟩ : ∃ z ∈ j, ‖(S.L z).p‖ ≤ E ∧ 2*a*aperture S i ≤ aim S i z := by
    rcases p.another t₀ cap l gap with h|h
    · exact ⟨u,t₀.hit.left,t₀.left,h⟩
    exact ⟨v,t₀.hit.right,t₀.right,h⟩
  have s := precise p.toVisit (oz.trans p.short)
  have q₀ := t₀.power m (p.left.trans t₀.limit)
  rw [← neg_sub,inner_neg_left] at s
  have mk := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos (mul_pos (by norm_num) p.pc) p.ap).le g 2) p.length.le
  rw [mul_pow,mul_left_comm,dist_sq p.toPose] at mk
  have dist := p.toThin.travel t₀.toThin p.fine t₀.fine cap
  rw [thinRatio,div_mul_eq_mul_div,le_div_iff₀ (pow_pos p.pc 2)]
  linarith only [mk,s,q₀,dist,drift _ _ (view S i) (view S j) p.left oz,
    mul_nonneg t₀.length.le (sq_nonneg (aim S j x)),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.pc.le p.cap 2) t₀.ma.le,
    mul_pos (pow_pos p.pc 2) p.ma,t₀.ma]

end Tall

end
end Voronoi.Chords
