import Voronoi.Exponent.LocalGap

/-!
# Signs at inner witnesses and the two radial regimes

The key estimates apply at one radial parameter at a time. Throughout
a whole run of one type, their leading vector is fixed. Here K bounds
the rescaled directions and the reciprocal transverse margin.
-/

namespace Voronoi.Exponent.Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : Quad E} {N T : E} {K ξ t d : ℝ} {f : Frame E} {a b : ℝ}

namespace Geometry

variable (h : Geometry G N K ξ)
include h

theorem pk : 0 < K := zero_lt_one.trans_le h.big

omit h [InnerProductSpace ℝ E] in
theorem sn (G : Quad E) : 0 ≤ G.s := norm_nonneg _

theorem su : G.s ≤ 2*K := by
  unfold Quad.s
  linarith only [norm_sub_le G.v G.w,h.left,h.right]

theorem V_bound : ‖G.V‖ ≤ K := avg_norm h.left h.right

theorem H_bound (z : E) : ‖G.H z‖ ≤ 2*K*G.s*‖z‖ := hess_norm h.left h.right z

theorem remainder (z : E) (hd : ‖z‖ ≤ d) :
    |G.value z - G.c| ≤ (G.p+K*G.s*d)*d := by
  have pd := (norm_nonneg _).trans hd
  have a := (abs_real_inner_le_norm G.g z).trans (mul_le_mul_of_nonneg_left hd h.pp.le)
  have b := (abs_real_inner_le_norm (G.H z) z).trans
    (mul_le_mul (h.H_bound z) hd (norm_nonneg _)
      ((norm_nonneg _).trans (h.H_bound z)))
  have ub : 2*K*G.s*‖z‖*d ≤ 2*K*G.s*d*d :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
      (mul_nonneg (mul_nonneg (by norm_num) h.pk.le) (sn G))) pd
  rw [Quad.value,show ∀ x y z : ℝ,x+y+z-x=y+z by intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold Quad.p
  linarith only [a,b,ub]

theorem inner_signs {x y : E} (lo : ‖x‖ ≤ d) (hi : ‖y‖ ≤ d)
    (n : G.value x ≤ 0) (p : 0 ≤ G.value y) :
    |G.c| ≤ (G.p+K*G.s*d)*d :=
  abs_le.mpr ⟨by linarith only [p,(abs_le.mp (h.remainder y hi)).2],
    by linarith only [n,(abs_le.mp (h.remainder x lo)).1]⟩

end Geometry

/-- The assumptions about the inner signs and a retained scale t. -/
structure Radial (G : Quad E) (K ξ d t : ℝ) : Prop where
  pt : 0 < t
  top : t ≤ 1
  dn : 0 ≤ d
  margin : d ≤ ξ*t
  tiny : ξ ≤ 1
  base : |G.c| ≤ (G.p+K*G.s*d)*d

namespace Geometry

variable (h : Geometry G N K ξ) (r : Radial G K ξ d t)
include h r

/-- The constant term divided by the linear scale in the first regime. -/
theorem c_first (first : G.s*t ≤ ξ*G.p) : |G.c| ≤ 2*K*ξ*G.p*t := by
  have de : d ≤ t := r.margin.trans (mul_le_of_le_one_left r.pt.le r.tiny)
  have sd := (mul_le_mul_of_nonneg_left de (sn G)).trans
    (first.trans (mul_le_of_le_one_left h.pp.le r.tiny))
  have sub : G.p+K*G.s*d ≤ 2*K*G.p := by
    linarith only [mul_le_mul_of_nonneg_left sd h.pk.le,le_mul_of_one_le_left h.pp.le h.big]
  refine r.base.trans ?_
  linarith only [mul_le_mul sub r.margin r.dn
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.pk.le) h.pp.le)]

theorem normal_first (first : G.s*t ≤ ξ*G.p) :
    |inner ℝ G.g N| ≤ 3*K^2*ξ*G.p := by
  have bound : |G.c| ≤ 2*K*ξ*G.p := (h.c_first r first).trans
    (mul_le_of_le_one_right (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) h.pk.le) h.err) h.pp.le) r.top)
  have e := le_mul_of_one_le_left (mul_nonneg h.pp.le h.err) h.big
  linarith only [h.linear,mul_le_mul_of_nonneg_left bound h.pk.le,
    mul_le_mul_of_nonneg_left e h.pk.le]

theorem c_second (second : G.p ≤ ξ*G.s*t) : |G.c| ≤ 2*K*ξ*G.s*t^2 := by
  have de : d ≤ t := r.margin.trans (mul_le_of_le_one_left r.pt.le r.tiny)
  have pt := (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sn G) r.tiny) r.pt.le)
  have sub : G.p+K*G.s*d ≤ 2*K*G.s*t := by
    linarith only [second,pt,mul_le_mul_of_nonneg_left de (mul_nonneg h.pk.le (sn G)),
      le_mul_of_one_le_left (mul_nonneg (sn G) r.pt.le) h.big]
  refine r.base.trans ?_
  linarith only [mul_le_mul sub r.margin r.dn (mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.pk.le) (sn G)) r.pt.le)]

theorem ps (second : G.p ≤ ξ*G.s*t) : 0 < G.s := by
  have u := h.pp.trans_le second
  exact pos_of_mul_pos_right (pos_of_mul_pos_left u r.pt.le) h.err

theorem V_normal (second : G.p ≤ ξ*G.s*t) : |inner ℝ G.V N| ≤ 2*K^2*ξ := by
  have a := second.trans ((mul_le_of_le_one_right (mul_nonneg h.err (sn G)) r.top).trans
    (mul_le_mul_of_nonneg_left h.su h.err))
  linarith only [h.average,mul_le_mul_of_nonneg_left a h.pk.le]

theorem W_normal (second : G.p ≤ ξ*G.s*t) : |inner ℝ G.W N| ≤ 2*K*ξ := by
  have a := second.trans (mul_le_of_le_one_right (mul_nonneg h.err (sn G)) r.top)
  apply le_of_mul_le_mul_left _ (h.ps r second)
  linarith only [h.change,mul_le_mul_of_nonneg_left a h.pk.le]

theorem H_factor (second : G.p ≤ ξ*G.s*t) (u : E) :
    G.H u = G.s • prod G.V G.W u :=
  hess_factor (sub_ne_zero.mp (norm_pos_iff.mp (h.ps r second))) u

theorem W_unit (second : G.p ≤ ξ*G.s*t) : ‖G.W‖ = 1 :=
  unit_diff (sub_ne_zero.mp (norm_pos_iff.mp (h.ps r second)))

theorem normal_second (second : G.p ≤ ξ*G.s*t) :
    ‖G.H N‖ ≤ 4*K^2*ξ*G.s := by
  rw [h.H_factor r second,norm_smul,Real.norm_eq_abs,abs_of_pos (h.ps r second)]
  have g : ‖prod G.V G.W N‖ ≤ 4*K^2*ξ := by
    unfold prod
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,h.W_unit r second,Real.norm_eq_abs,Real.norm_eq_abs,mul_one]
    linarith only [mul_le_mul (h.W_normal r second) h.V_bound (norm_nonneg _)
      ((abs_nonneg _).trans (h.W_normal r second)),h.V_normal r second]
  rw [mul_comm _ G.s]
  exact mul_le_mul_of_nonneg_left g (sn G)

end Geometry

/-- No loss in the lower bound is allowed to depend on how small
the angle between the two sites is. -/
theorem transverse_second (h : Geometry G f.N K ξ) (r : Radial G K ξ d t)
    (second : G.p ≤ ξ*G.s*t) (dir : Transverse f T a b) (margin : 1 ≤ K*a)
    (small : 48*K^3*ξ ≤ 1) : G.s ≤ 28*K^2*‖G.H T‖ := by
  obtain ⟨L,dual⟩ := h.dual
  have p := transverse_bound dual (h.W_unit r second) h.V_bound dir
  have q : a/2 ≤ 12*K^2*ξ + 7*K*‖prod G.V G.W T‖ := by
    linarith only [p,h.V_normal r second,mul_le_mul_of_nonneg_left (h.W_normal r second) h.pk.le,
      mul_le_mul_of_nonneg_right h.big (norm_nonneg (prod G.V G.W T))]
  have main : 1 ≤ 28*K^2*‖prod G.V G.W T‖ := by
    linarith only [small,margin,mul_le_mul_of_nonneg_left q h.pk.le]
  rw [h.H_factor r second,norm_smul,Real.norm_eq_abs,abs_of_pos (h.ps r second)]
  linarith only [mul_le_mul_of_nonneg_right main (h.ps r second).le]

end Voronoi.Exponent.Local
