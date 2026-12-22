import Voronoi.Aspect.Pressure

/-!
# The weighted obstacle determines the sign of a transverse turn
-/

namespace Voronoi.Aspect

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {z z' : S.label}
open Breadth
open Bundle (stretch expanded projection station_step measured translate perpendicular)
variable {m l₀' : ℕ}

namespace Push
variable (p : Push U X Y W c θ D a b)
include p

theorem positive (pc : 0 < c) (pt : 0 < θ) (pd : 0 < D) : 0 < ‖W‖ :=
  (show 0 < 1000000*c*θ*D by positivity).trans_le p.size.1

theorem rise (tiny : 1000*c ≤ 1) (pd : 0 < D)
    (low : 200*b ≤ a) : a ≤ 200*(θ*‖X-Y‖) := by
  have t := (real_inner_le_norm (X-Y) W).trans
    (mul_le_mul_of_nonneg_left p.size.2 (norm_nonneg _))
  have v : 0 ≤ θ*‖X-Y‖*D := by
    have e : 0 ≤ θ*D := by linarith only [p.size.2,norm_nonneg W]
    linarith only [mul_nonneg e (norm_nonneg (X-Y))]
  apply le_of_mul_le_mul_left _ pd
  linarith only [p.push,t,mul_le_mul_of_nonneg_right tiny v,
    mul_le_mul_of_nonneg_right low pd.le,v]

theorem sign (pc : 0 < c) (tiny : 1000*c ≤ 1) (pt : 0 < θ) (small : θ ≤ c)
    (pd : 0 < D) (pa : 0 < a) (u : ‖U‖ = 1) (m : ‖X‖ = 1) (n : ‖Y‖ = 1)
    (cap : ‖X-Y‖ ≤ c) (e : a ≤ 200*(θ*‖X-Y‖))
    (ok : 200*b ≤ a ∨ b ≤ c*(θ*‖X-Y‖)) :
    ‖X-Y‖ ≤ 4*inner ℝ (Frame.direction W) (X-Y) := by
  have w := p.positive pc pt pd
  let V := Frame.direction W
  let t := ‖X-Y‖
  have d : 0 < t := by
    by_contra! h
    linarith only [e,pa,mul_nonpos_of_nonneg_of_nonpos pt.le h]
  have k : 0 < θ*t := mul_pos pt d
  have low : |inner ℝ U (X-Y)| ≤ 1/100*‖X-Y‖ := by
    have z : b ≤ θ*t := by
      rcases ok with g|g
      · linarith only [g,e]
      linarith only [g,mul_le_mul_of_nonneg_right tiny k.le,k]
    have h : θ*t ≤ 1/1000*t := by
      linarith only [mul_le_mul_of_nonneg_right small d.le,mul_le_mul_of_nonneg_right tiny d.le]
    have l : a+b+θ*t ≤ t := by linarith only [z,h,e,d]
    linarith only [p.axis,mul_le_mul_of_nonneg_left l pc.le,mul_le_mul_of_nonneg_right tiny d.le,d]
  have flat : |inner ℝ U V| ≤ 1-100*(1/100) := by
    apply le_of_mul_le_mul_right _ w
    unfold V
    rw [coord w,p.across,abs_zero]
    norm_num
  have tilt : |inner ℝ V X| ≤ 4*(1/100) := by
    apply le_of_mul_le_mul_right _ w
    unfold V
    rw [real_inner_comm X,coord w]
    linarith only [p.tip,mul_le_mul_of_nonneg_left e pd.le,p.size.1,
      mul_le_mul_of_nonneg_left cap (mul_pos pt pd).le, mul_pos (mul_pos pc pt) pd]
  have abs := detect u (Frame.dir_unit w) m n flat p.flat tilt (by norm_num)
    (by linarith only [cap,tiny]) low
  rcases le_total 0 (inner ℝ (Frame.direction W) (X-Y)) with v|v
  · rw [abs_of_nonneg v] at abs
    linarith only [abs,d]
  rw [abs_of_nonpos v] at abs
  have q : t*‖W‖ ≤ 4*(-inner ℝ (X-Y) W) := by
    have r := mul_le_mul_of_nonneg_right abs w.le
    rw [real_inner_comm (X-Y),neg_mul,mul_comm (inner ℝ (X-Y) (Frame.direction W)),← real_inner_smul_right,← Frame.dir_eq w] at r
    linarith only [r,mul_pos d w]
  have g : 200*b ≤ a+200*c*(θ*t) := by
    rcases ok with b|b <;> linarith only [b,pa,mul_pos pc k]
  linarith only [q,mul_le_mul_of_nonneg_right g pd.le,p.push,
    mul_le_mul_of_nonneg_right p.size.1 d.le,mul_pos pd pa,mul_pos (mul_pos pc k) pd]

end Push

end
end Voronoi.Aspect
