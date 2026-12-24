import Voronoi.Chords.Loss

/-!
# Incompatible offset lengths at the large end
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

/-- In a fork the first occurrence uses lines u and y. The later
occurrence uses x and y. The longer offset difference is put first. -/
structure Fork (S : Sample R3 χ) (c : ℝ) (i j : Finset S.label) (x y u : S.label) : Prop where
  later : Mixed S c i x y
  early : Mixed S c j u y
  cap : change S i j ≤ 1
  jump : Jump c (S.d j) (S.d i)
  left : ‖(S.L x).p‖ ≤ S.d j
  right : ‖(S.L u).p‖ ≤ S.d i
  high : High S c x y i
  back : High S c x y j
  thin : width S u y ≤ c^2*S.d j
  near : ‖axis S x y-axis S u y‖ ≤ c^2/100000000
  bad : 50000*width S x y ≤ c^2*width S u y

namespace Fork
variable (p : Fork S c i j x y u)
include p

theorem upper :
    inner ℝ (axis S u y) (view S i) ≤ c^2*speed S i x y := by
  apply le_of_mul_le_mul_left _ p.early.pw
  rw [p.early.axis_dot]
  have z := p.later.power p.later.hit.right p.right
  have v := mul_le_mul_of_nonneg_right p.bad p.later.fast.le
  rw [mul_assoc,p.later.rate] at v
  unfold spanVec
  linarith only [v,z,mul_nonneg p.later.length.le (sq_nonneg (aim S i u)),p.later.ma]

theorem reverse :
    inner ℝ (axis S x y) (view S j) ≤ c^2*(speed S i x y + speed S j u y)
      + c^2/10000000*change S i j := by
  have s : 1000000000*S.d j ≤ c^2*S.d i := by
    have e : c^3 ≤ c^2 := pow_le_pow_of_le_one p.later.pc.le p.later.cap (by decide)
    exact (show 1000000000*S.d j ≤ _ from p.jump).trans
      (mul_le_mul_of_nonneg_right e p.later.pd.le)
  have f : aperture S j ≤ c^2*speed S j u y := by
    apply le_of_mul_le_mul_left _ p.early.pw
    rw [mul_left_comm,p.early.rate,mass]
    linarith only [mul_le_mul_of_nonneg_right p.thin p.early.ap.le]
  have b : 10000000000*slope S x y*S.d j ≤ c^2*width S x y := p.back
  have a : 0 ≤ change S i j := norm_nonneg _
  apply le_of_mul_le_mul_left _ p.later.pw
  rw [p.later.axis_dot,mul_add,mul_left_comm _ (c^2),mul_add,p.later.rate,mass]
  linarith only [movement p.later p.early p.left,mul_le_mul_of_nonneg_right b a,
    mul_le_mul_of_nonneg_right s p.later.ap.le,mul_le_mul_of_nonneg_left f p.later.pw.le,
    mul_pos p.early.pd p.later.ap,mul_nonneg (mul_pos p.later.ps p.early.pd).le a]

end Fork

namespace Fork
variable (p : Fork S c i j x y u)
include p

theorem turn :
    change S i j ≤ 2000000*(speed S i x y + speed S j u y) := by
  have a : 0 ≤ change S i j := norm_nonneg _
  have x₀ := p.later.fast
  have y₀ := p.early.fast
  have v := screen_pos p.later.unit p.early.unit p.cap (S.L y).unit p.later.axis_unit
    (p.later.normal p.high (by simp : y ∈ ({x,y} : Finset S.label)))
    (p.near.trans (by linarith only [p.later.unit_sq])) p.reverse p.upper
    (by positivity) (by positivity)
  have nx := p.later.projection p.later.hit.right
  have ny := p.early.projection p.early.hit.right
  unfold aim at nx ny
  unfold change at v a ⊢
  linarith only [v,p.later.dot_upper,p.early.dot_upper,nx,ny,p.later.size_speed,p.early.size_speed,
    mul_le_mul_of_nonneg_right p.later.unit_sq x₀.le,
    mul_le_mul_of_nonneg_right p.later.unit_sq y₀.le,
    mul_le_mul_of_nonneg_right p.later.unit_sq a,x₀,y₀]

theorem impossible : False := by
  have a : 0 ≤ change S i j := norm_nonneg _
  have e := (real_inner_le_norm (axis S x y-axis S u y) (view S i-view S j)).trans
    (mul_le_mul_of_nonneg_right p.near a)
  rw [inner_sub_left,inner_sub_right,inner_sub_right] at e
  rw [show ‖view S i-view S j‖ = change S i j from rfl] at e
  have t := mul_le_mul_of_nonneg_left p.turn (sq_nonneg c)
  linarith only [e,p.later.dot_lower,p.early.dot_lower,p.upper,p.reverse,t,
    mul_pos (pow_pos p.later.pc 2) p.later.fast,mul_pos (pow_pos p.later.pc 2) p.early.fast]

end Fork

end
end Voronoi.Chords
