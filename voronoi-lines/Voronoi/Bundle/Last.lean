import Voronoi.Bundle.Drift

/-!
# A late witness on a different edge
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}

def alike (S : Sample R3 χ) (c θ : ℝ) (y v : S.label) :=
  4*cone (16/c)*‖(S.L y).u-(S.L v).u‖ ≤ c*θ

theorem travel_angle (S : Sample R3 χ) (i j : Finset S.label) (y v : S.label) :
    aim S i y ≤ aim S i v+aim S j y+aim S j v+
      ‖(S.L y).u-(S.L v).u‖*‖view S i-view S j‖ := by
  let U := (S.L y).u
  let V := (S.L v).u
  let X := view S i
  let Y := view S j
  have b := abs_real_inner_le_norm (U-V) (X-Y)
  rw [inner_sub_left,inner_sub_right,inner_sub_right] at b
  change |inner ℝ U X| ≤ |inner ℝ V X|+|inner ℝ U Y|+|inner ℝ V Y|+‖U-V‖*‖X-Y‖
  rw [abs_le] at b ⊢
  constructor <;> linarith only [b.1,b.2,le_abs_self (inner ℝ V X),neg_le_abs (inner ℝ V X),
    le_abs_self (inner ℝ U Y),neg_le_abs (inner ℝ U Y),
    le_abs_self (inner ℝ V Y),neg_le_abs (inner ℝ V Y)]

namespace Thin
variable (p : Thin S c θ E i x y) (t : Thin S c θ E j u v)
include p t

theorem late (a : Restricted S c θ E i) (b : Restricted S c θ E j)
    (cap : ‖view S i-view S j‖ ≤ 1) (k : 1 ≤ B) (size : mass S j ≤ B*mass S i)
    (gap : 10000*B*S.d i ≤ c*S.d j) :
    aperture S j ≤ c/10000*aperture S i ∧
    aim S j x ≤ c/10*aperture S i ∧ aim S j y ≤ c/10*aperture S i := by
  have z := p.projection_at_end t a b cap p.hit.left p.left k size
  have w := p.projection_at_end t a b cap p.hit.right p.right k size
  unfold mass at size w z
  have g := mul_le_mul_of_nonneg_right gap p.ap.le
  have h := mul_pos (mul_pos (one_pos.trans_le k) p.pd) p.ap
  refine ⟨le_of_mul_le_mul_left ?_ t.pd,le_of_mul_le_mul_left ?_ t.pd,
    le_of_mul_le_mul_left ?_ t.pd⟩ <;> linarith only [g,size,z,w,h]

theorem forward (a : Restricted S c θ E i) (b : Restricted S c θ E j)
    (cap : ‖view S i-view S j‖ ≤ 1) (align : alike S c θ y v)
    (gap : 10000*S.d i ≤ c*S.d j) : mass S i ≤ thinRatio c*mass S j := by
  rcases le_total (mass S i) (mass S j) with l|l
  · exact l.trans (le_mul_of_one_le_left t.ma.le (thinRatio_ge p.pc p.cap))
  obtain ⟨r,_,w⟩ := p.late t a b cap (B:=1) le_rfl (by simpa using l) (by linarith only [gap])
  have cmp : θ*‖view S i-view S j‖ ≤ 2*cone (16/c)*aperture S i := by
    have d : aperture S j ≤ aperture S i := by
      linarith only [r,mul_le_mul_of_nonneg_right p.cap p.ap.le,p.ap]
    linarith only [p.distance t cap,mul_le_mul_of_nonneg_left d p.qp.le]
  have z : ‖(S.L y).u-(S.L v).u‖*‖view S i-view S j‖ ≤ c/2*aperture S i := by
    apply le_of_mul_le_mul_left _ p.pt
    unfold alike at align
    linarith only [mul_le_mul_of_nonneg_left cmp (norm_nonneg ((S.L y).u-(S.L v).u)),
      mul_le_mul_of_nonneg_right align p.ap.le]
  have bound : 2*c*aperture S i ≤ aim S i v := by
    linarith only [p.large,travel_angle S i j y v,t.projection t.hit.right,z,w,r,mul_pos p.pc p.ap]
  have mk : (2*c)^2*mass S i ≤ ‖S.X i‖*(aim S i v)^2 := by
    have f := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos (mul_pos (by norm_num) p.pc) p.ap).le bound 2) p.length.le
    rw [mul_pow,sq (aperture S i),mul_left_comm,← mul_assoc ‖S.X i‖,p.spread] at f
    exact f
  have h := two_edges p.toVisit t.toVisit (p.left.trans t.limit) (t.right.trans p.short)
    p.left t.right
  rw [thinRatio,div_mul_eq_mul_div,le_div_iff₀ (pow_pos p.pc 2)]
  have q₀ := p.travel t a b cap
  linarith only [mk,h,q₀,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ p.pc.le p.cap 2) t.ma.le,mul_pos (pow_pos p.pc 2) p.ma,t.ma]

end Thin

end
end Voronoi.Bundle
