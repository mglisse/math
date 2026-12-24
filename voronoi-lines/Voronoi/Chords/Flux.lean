import Voronoi.Chords.Base

/-!
# A common large endpoint controls two masses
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

/-- Case I. A comparison can be requested at the other mark's diameter. -/
def Low (S : Sample R3 χ) (c : ℝ) (x y : S.label) (i : Finset S.label) :=
  1000000*width S x y ≤ c^2*slope S x y*S.d i

namespace Mixed
variable (p : Mixed S c i x y) (t₀ : Mixed S c j u y)
include p

theorem unit_sq : c^2 ≤ 1 := by simpa using pow_le_pow_left₀ p.pc.le p.cap 2

include t₀
theorem slope_turn (l : change S i j ≤ 1) :
    slope S u y * change S i j ≤
      16*(aim S i u + 201*aperture S i + 402*aperture S j) := by
  linarith only [rotation p.toPose t₀.toPose t₀.hit.ne t₀.turn l,
    p.projection p.hit.right,t₀.projection t₀.hit.left,t₀.projection t₀.hit.right]

theorem flux (l : change S i j ≤ 1) (a : Low S c u y i) (b : Low S c u y j) :
    4*width S u y * change S i j ≤
      mass S i + c^2*mass S j + ‖S.X i‖*(aim S i u)^2 := by
  let d := min (S.d i) (S.d j)
  have pd : 0 < d := lt_min p.pd t₀.pd
  have sm : 1000000*width S u y ≤ c^2*slope S u y*d := by
    rcases min_choice (S.d i) (S.d j) with e|e
    · unfold d; rw [e]; exact a
    unfold d; rw [e]; exact b
  have ed : c^2*d ≤ S.d i := (mul_le_of_le_one_left pd.le p.unit_sq).trans (min_le_left _ _)
  have ef : c^2*d ≤ c^2*S.d j :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_left (p.slope_turn t₀ l) (mul_nonneg (sq_nonneg c) pd.le)
  have cy := mul_pos (pow_pos p.pc 2) t₀.ma
  have y := young p.toPose (aim S i u)
  have ch : 0 ≤ change S i j := norm_nonneg _
  have ai : 0 ≤ aim S i u := abs_nonneg _
  unfold mass at cy y ⊢
  linarith only [h,cy,y,mul_le_mul_of_nonneg_right sm ch,mul_le_mul_of_nonneg_right ed ai,
    mul_le_mul_of_nonneg_right ed p.ap.le,mul_le_mul_of_nonneg_right ef t₀.ap.le,
    mul_pos p.pd p.ap,mul_nonneg p.length.le (sq_nonneg (aim S i u))]

/-- Comparison is possible in either order of the diameters. -/
theorem pressure (l : change S i j ≤ 1) (a : Low S c u y i) (b : Low S c u y j)
    (e : ‖(S.L u).p‖ ≤ S.d i) :
    c^2 * mass S j ≤ 10000*mass S i ∧ aim S i u ≤ 400*aperture S i := by
  have r : 2*inner ℝ (spanVec S u y) (view S i) + ‖S.X i‖*aim S i u^2 ≤
      50000 * mass S i := p.power p.hit.right e
  have v : 8*c^2 * mass S j ≤ 2*inner ℝ (spanVec S u y) (view S j) := t₀.offset_pos
  have d := dip S j i u y
  rw [change_symm] at d
  have w := p.flux t₀ l a b
  have y := mul_pos (pow_pos p.pc 2) t₀.ma
  constructor
  · linarith only [r,v,d,w,mul_nonneg p.length.le (sq_nonneg (aim S i u)),p.ma]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) p.ap.le)
  apply le_of_mul_le_mul_left _ p.length
  rw [mul_pow,mul_left_comm,dist_sq p.toPose]
  linarith only [r,v,d,w,y,p.ma]

end Mixed

end
end Voronoi.Chords
