import Voronoi.Exponent.Regimes

/-!
# Leading vectors of local comparisons

A single set of inequalities handles the linear and quadratic regimes.
The leading vector at scale t is g or t H T, respectively.
-/

namespace Voronoi.Exponent.Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : Quad E} {N T : E} {K ξ t d : ℝ} {f : Frame E} {a b : ℝ}

noncomputable def cost (K : ℝ) := 28*K^2*(1+2*K+4*K^2)

theorem cost_bounds (big : 1 ≤ K) :
    1 ≤ cost K ∧ 2*K ≤ cost K ∧ 3*K^2 ≤ cost K ∧
    28*K^2 ≤ cost K ∧ 2*K*(28*K^2) ≤ cost K ∧ 4*K^2*(28*K^2) ≤ cost K := by
  have p := zero_lt_one.trans_le big
  have e : K ≤ K^2 := by nlinarith
  unfold cost
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [e,big,pow_pos p 3,pow_pos p 4]

structure Leading (G : Quad E) (N T : E) (K ξ t : ℝ) (L : E) (c : ℝ) : Prop where
  pt : 0 < t
  pk : 1 ≤ K
  small : 0 ≤ ξ
  unitN : ‖N‖ = 1
  unitT : ‖T‖ = 1
  pos : 0 < ‖L‖
  cn : 0 ≤ c
  ct : c ≤ 1
  base : |G.c| ≤ cost K * ξ * t * ‖L‖
  normal : |inner ℝ L N| ≤ cost K * ξ * ‖L‖
  start : ‖G.g - c • L‖ ≤ cost K * ξ * ‖L‖
  center : ‖G.grad (t • T) - L‖ ≤ cost K * ξ * ‖L‖
  tilt : t*‖G.H N‖ ≤ cost K * ξ * ‖L‖
  bound : ∀ z, t*‖G.H z‖ ≤ cost K * ‖L‖ * ‖z‖

theorem leading_first (h : Geometry G N K ξ) (r : Radial G K ξ d t)
    (first : G.s*t ≤ ξ*G.p) (unit : ‖N‖ = 1) (uT : ‖T‖ = 1) :
    Leading G N T K ξ t G.g 1 := by
  obtain ⟨big,c₂,c₃,_⟩ := cost_bounds h.big
  have b (z : E) : t*‖G.H z‖ ≤ cost K * ξ * G.p * ‖z‖ := by
    have d := mul_le_mul c₂ first (mul_nonneg (Geometry.sn G) r.pt.le)
      (zero_le_one.trans big)
    linarith only [mul_le_mul_of_nonneg_right d (norm_nonneg z),
      mul_le_mul_of_nonneg_left (h.H_bound z) r.pt.le]
  have pc := zero_lt_one.trans_le big
  refine ⟨r.pt,h.big,h.err,unit,uT,h.pp,zero_le_one,le_refl _,?_,?_,?_,?_,?_,?_⟩
  · change |G.c| ≤ cost K * ξ * t * G.p
    linarith only [h.c_first r first,mul_le_mul_of_nonneg_right c₂
      (mul_nonneg (mul_nonneg h.err h.pp.le) r.pt.le)]
  · change |inner ℝ G.g N| ≤ cost K * ξ * G.p
    linarith only [h.normal_first r first,mul_le_mul_of_nonneg_right c₃
      (mul_nonneg h.err h.pp.le)]
  · rw [one_smul,sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg pc.le h.err) h.pp.le
  · rw [Quad.grad,add_sub_cancel_left,Quad.H,hess_smul,norm_smul,Real.norm_eq_abs,
      abs_of_pos r.pt]
    simpa only [uT,mul_one] using b T
  · simpa only [unit,mul_one] using b N
  · intro z
    have g := mul_le_mul_of_nonneg_left r.tiny
      (mul_nonneg (mul_nonneg pc.le h.pp.le) (norm_nonneg z))
    change t * ‖G.H z‖ ≤ cost K * G.p * ‖z‖
    linarith only [b z,g]

theorem leading_second (h : Geometry G f.N K ξ) (r : Radial G K ξ d t)
    (second : G.p ≤ ξ*G.s*t) (dir : Transverse f T a b) (margin : 1 ≤ K*a)
    (small : 48*K^3*ξ ≤ 1) (uT : ‖T‖ = 1) :
    Leading G f.N T K ξ t (t • G.H T) 0 := by
  obtain ⟨_,_,_,c₁,c₂,c₃⟩ := cost_bounds h.big
  have a₀ := transverse_second h r second dir margin small
  have pos := h.ps r second
  have l := pos_of_mul_pos_right (pos.trans_le a₀)
    (by positivity : 0 ≤ 28*K^2)
  have sz : ‖t • G.H T‖ = t*‖G.H T‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos r.pt]
  have a₁ : G.s ≤ cost K*‖G.H T‖ :=
    a₀.trans (mul_le_mul_of_nonneg_right c₁ l.le)
  have a₂ : 2*K*G.s ≤ cost K*‖G.H T‖ := by
    linarith only [mul_le_mul_of_nonneg_left a₀ (mul_nonneg (by norm_num : (0:ℝ)≤2) h.pk.le),
      mul_le_mul_of_nonneg_right c₂ l.le]
  have tilt : t*‖G.H f.N‖ ≤ cost K*ξ*‖t • G.H T‖ := by
    have x : 4*K^2*G.s ≤ cost K*‖G.H T‖ := by
      linarith only [mul_le_mul_of_nonneg_left a₀ (by positivity : 0 ≤ 4*K^2),
        mul_le_mul_of_nonneg_right c₃ l.le]
    rw [sz]
    linarith only [mul_le_mul_of_nonneg_left (h.normal_second r second) r.pt.le,
      mul_le_mul_of_nonneg_left x (mul_nonneg r.pt.le h.err)]
  refine ⟨r.pt,h.big,h.err,f.normN,uT,(mul_pos r.pt l).trans_eq sz.symm,
    le_refl _,zero_le_one,?_,?_,?_,?_,tilt,?_⟩
  · rw [sz]
    linarith only [h.c_second r second,
      mul_le_mul_of_nonneg_right a₂ (mul_nonneg h.err (sq_nonneg t))]
  · have g := axis_bound uT (G.H f.N)
    rw [real_inner_smul_left,Quad.H,symmetric,abs_mul,abs_of_pos r.pt]
    exact (mul_le_mul_of_nonneg_left g r.pt.le).trans tilt
  · rw [zero_smul,sub_zero,sz]
    change G.p ≤ _
    linarith only [second,mul_le_mul_of_nonneg_left a₁ (mul_nonneg h.err r.pt.le)]
  · rw [sz,Quad.grad,Quad.H,hess_smul,add_sub_cancel_right]
    change G.p ≤ cost K*ξ*(t*‖G.H T‖)
    linarith only [second,mul_le_mul_of_nonneg_left a₁ (mul_nonneg h.err r.pt.le)]
  · intro z
    rw [sz]
    linarith only [mul_le_mul_of_nonneg_left (h.H_bound z) r.pt.le,
      mul_le_mul_of_nonneg_right a₂ (mul_nonneg r.pt.le (norm_nonneg z))]

end Voronoi.Exponent.Local
