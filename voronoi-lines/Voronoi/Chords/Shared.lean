import Voronoi.Chords.Fork

/-!
# Change of aperture at a common small endpoint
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

structure Shared (S : Sample R3 χ) (c : ℝ) (i j : Finset S.label) (x y v : S.label) : Prop where
  early : Mixed S c i x y
  later : Mixed S c j x v
  cap : change S i j ≤ 1
  order : S.d i ≤ S.d j
  left : ‖(S.L y).p‖ ≤ S.d j
  right : ‖(S.L v).p‖ ≤ S.d i
  high : High S c x y i
  next : High S c x y j
  near : ‖axis S x y-axis S x v‖ ≤ 1/100
  smaller : width S x y ≤ width S x v

namespace Shared
variable (p : Shared S c i j x y v)
include p

theorem turn :
    width S x y * change S i j ≤ 3000000*(mass S i+mass S j) := by
  have b : inner ℝ (-axis S x y) (view S j) ≤ 25000*mass S j/width S x y := by
    rw [inner_neg_left,le_div_iff₀ p.early.pw,mul_comm,mul_neg,p.early.axis_dot]
    have e := p.later.power p.later.hit.left p.left
    rw [← neg_sub,inner_neg_left] at e
    unfold spanVec
    linarith only [e,mul_nonneg p.later.length.le (sq_nonneg (aim S j y))]
  have d : inner ℝ (-axis S x v) (view S i) ≤ 25000*mass S i/width S x v := by
    rw [inner_neg_left,le_div_iff₀ p.later.pw,mul_comm,mul_neg,p.later.axis_dot]
    have e := p.early.power p.early.hit.left p.right
    rw [← neg_sub,inner_neg_left] at e
    unfold spanVec
    linarith only [e,mul_nonneg p.early.length.le (sq_nonneg (aim S i v))]
  have m := p.early.ma
  have n := p.later.ma
  have a := p.early.pw
  have w := p.later.pw
  have t := screen_pos p.early.unit p.later.unit p.cap (S.L x).unit
    ((norm_neg _).trans p.early.axis_unit)
    (by rw [inner_neg_right,abs_neg]; exact p.early.normal p.high (by simp))
    (by rw [neg_sub_neg,norm_sub_rev]; exact p.near)
    b d (by positivity) (by positivity)
  rw [inner_neg_left,inner_neg_left,abs_neg,abs_neg] at t
  have lo : speed S j x v ≤ mass S j / width S x y :=
    div_le_div_of_nonneg_left n.le a p.smaller
  have hi := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 25000) m.le)
    a p.smaller
  rw [show 25000*mass S i / width S x y = 25000*speed S i x y from (mul_div_assoc _ _ _)] at hi
  rw [mul_div_assoc] at t
  have lx := p.early.projection p.early.hit.left
  have hx := p.later.projection p.later.hit.left
  unfold aim at lx hx
  have g : change S i j ≤ 3000000*(speed S i x y+mass S j/width S x y) := by
    unfold change
    linarith only [t,lo,hi,p.early.dot_upper,p.later.dot_upper,p.early.size_speed,
      p.later.size_speed,lx,hx,p.early.fast,p.later.fast]
  have z := mul_le_mul_of_nonneg_left g a.le
  rwa [mul_left_comm _ (3000000:ℝ),mul_add,p.early.rate,mul_div_cancel₀ _ a.ne'] at z

end Shared

namespace Shared
variable (p : Shared S c i j x y v)
include p

theorem twist :
    1000*slope S x y * change S i j ≤ c*(aperture S i+aperture S j) := by
  apply le_of_mul_le_mul_left _ p.early.pw
  have a : 10000000000*slope S x y * S.d i ≤ c^2*width S x y := p.high
  have b : 10000000000*slope S x y * S.d j ≤ c^2*width S x y := p.next
  have f : c^2 ≤ c := by simpa [sq] using mul_le_of_le_one_left p.early.pc.le p.early.cap
  have t := mul_le_mul_of_nonneg_left p.turn p.early.ps.le
  unfold mass at t
  linarith only [t,mul_le_mul_of_nonneg_right a p.early.ap.le,
    mul_le_mul_of_nonneg_right b p.later.ap.le,mul_le_mul_of_nonneg_right f
      (mul_pos p.early.pw (add_pos p.early.ap p.later.ap)).le,
    mul_pos p.early.pc (mul_pos p.early.pw (add_pos p.early.ap p.later.ap))]

theorem competitor :
    aim S j y ^ 2 ≤ 7000000 * (aperture S i+aperture S j) * aperture S j := by
  have z := p.later.power p.later.hit.left p.left
  rw [← neg_sub,inner_neg_left] at z
  have w := dip S j i x y
  rw [change_symm] at w
  unfold spanVec at w
  have e : ‖S.X j‖*aim S j y^2 ≤ 7000000*(mass S i+mass S j) := by
    linarith only [w,p.turn,p.early.offset_le,z,p.early.ma,p.later.ma]
  apply le_of_mul_le_mul_left _ p.later.length
  rw [mul_left_comm _ (7000000*_ : ℝ),p.later.spread]
  unfold mass at e
  linarith only [e,mul_le_mul_of_nonneg_right p.order p.early.ap.le]

theorem aperture_bound : c^2*aperture S i ≤ 100000000*aperture S j := by
  by_contra! h
  have v : aperture S j ≤ aperture S i := by
    linarith only [h,p.later.ap,mul_le_mul_of_nonneg_right p.early.unit_sq p.early.ap.le]
  have w : aim S i y ≤ aim S i x + aim S j y + aim S j x + slope S x y * change S i j :=
    travel_angle S i j y x
  have u : c*aperture S i ≤ aim S j y := by
    linarith only [p.twist,w,p.early.small,p.early.large,p.later.small,
      mul_le_mul_of_nonneg_left v p.early.pc.le,mul_pos p.early.pc p.early.ap]
  linarith only [pow_le_pow_left₀ (mul_pos p.early.pc p.early.ap).le u 2,p.competitor,
    mul_lt_mul_of_pos_right h p.early.ap,mul_le_mul_of_nonneg_right v p.later.ap.le,
    mul_pos p.early.ap p.later.ap]

end Shared

end
end Voronoi.Chords
