import Voronoi.Exponent.LocalOrientation

/-!
# Rates of travel in the close case

The bounds on the sum of residuals hold on the entire box, including
the middle bisector. All constants are independent of separations
between individual lines.
-/

namespace Voronoi.Exponent.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Scale E} {f : Frame E} {O T U : E} {i j : Site E}
variable {θ t y x a b K η ξ : ℝ}

theorem gradient_change (O Z : E) (hv : ‖s.v i‖ ≤ K) :
    ‖s.Q i (O+Z)-s.Q i O‖ ≤ K^2*‖Z‖ := by
  rw [s.gradient_shift,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  have pk := (norm_nonneg _).trans hv
  have d := (abs_real_inner_le_norm (s.v i) Z).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  exact (mul_le_mul d hv (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem residual_change (O Z : E) (hv : ‖s.v i‖ ≤ K) :
    ‖s.A i (O+Z)-s.A i O‖ ≤ (1+K^2)*‖Z‖ := by
  have e : s.A i (O+Z)-s.A i O = Z-s.P (s.P (s.Q i (O+Z)-s.Q i O)) := by
    rw [s.residual,s.residual,map_sub,map_sub]
    abel
  rw [e]
  have g := (s.contract _).trans ((s.contract _).trans (gradient_change O Z hv))
  exact (norm_sub_le _ _).trans ((add_le_add le_rfl g).trans_eq (by ring))

theorem Aligned.move (h : Aligned f.N (s.A i O) K ξ) (hv : ‖s.v i‖ ≤ K)
    {Z : E} (size : ‖Z‖ ≤ 3*θ) :
    Aligned f.N (s.A i (O+Z)) K (ξ+3*(1+K^2)*θ) := by
  obtain ⟨r,hr,err⟩ := h
  have a := (residual_change O Z hv).trans
    (mul_le_mul_of_nonneg_left size (by positivity))
  exact ⟨r,hr,(norm_sub_le_norm_sub_add_norm_sub _ (s.A i O) _).trans
    ((add_le_add a err).trans_eq (by ring))⟩

theorem disp_small (pθ : 0 < θ) (tiny : η ≤ 1) (unit : ‖T‖ = 1)
    (ht : t ∈ Icc (θ-θ/2) (θ+θ/2))
    (hy : y ∈ Icc (-(η*θ/4)) (η*θ/4)) (hx : x ∈ Icc (-(η*θ/4)) (η*θ/4)) :
    ‖disp f T t y x‖ ≤ 3*θ := by
  have pos : 0 < t := by linarith only [ht.1,pθ]
  have z := (norm_add_le (t • T + y • f.N) (x • f.e)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos pos,unit,f.normN,f.norme,mul_one] at z
  exact z.trans (by linarith only [ht.2,abs_le.mpr hy,abs_le.mpr hx,
    mul_le_of_le_one_left pθ.le tiny,pθ])

theorem rates (dir : Transverse f T a b) (big : 1 ≤ K) (margin : 1 ≤ K*a)
    (error : ξ ≤ 1/(4*K^2)) {r : ℝ}
    (depth : 2 ≤ K*r) (approx : ‖s.chart U - r • f.N‖ ≤ ξ) :
    |along s f a U| ≤ 1/(4*K) ∧ 1/K ≤ rise s f a b U := by
  have pk := zero_lt_one.trans_le big
  have early : ξ ≤ 1/(4*K) := error.trans (one_div_le_one_div_of_le
    (by positivity) (by nlinarith only [big]))
  have dist : |along s f a U| ≤ 1/(4*K) := by
    have e := (axis_bound f.normT _).trans approx
    rw [inner_sub_left,real_inner_smul_left,f.NT,mul_zero,sub_zero,
      real_inner_comm f.T _] at e
    rw [along_apply,abs_mul,abs_of_pos (inv_pos.mpr dir.pos)]
    have ai : a⁻¹ ≤ K := (inv_le_iff_one_le_mul₀ dir.pos).mpr margin
    refine (mul_le_mul ai e (abs_nonneg _) pk.le).trans ?_
    exact (mul_le_mul_of_nonneg_left error pk.le).trans_eq (by field_simp)
  have he := (axis_bound f.normN _).trans approx
  rw [inner_sub_left,real_inner_smul_left,f.NN,mul_one,real_inner_comm f.N _] at he
  have g : b*along s f a U ≤ 1/(4*K) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul dir.normal dist (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have dr : 2/K ≤ r := (div_le_iff₀ pk).mpr (by rwa [mul_comm])
  refine ⟨dist,?_⟩
  rw [rise_apply]
  have eq : 2/K = 1/K + 1/(4*K)+1/(4*K)+1/(4*K)+1/(4*K) := by field_simp; ring
  linarith only [dr,eq,(abs_le.mp he).1,early,g,show 0 ≤ 1/((4:ℝ)*K) by positivity]

theorem speed (dir : Transverse f T a b) (big : 1 ≤ K) (margin : 1 ≤ K*a)
    (pθ : 0 < θ) (tiny : η ≤ 1) (unit : ‖T‖ = 1)
    (error : 2*(ξ+3*(1+K^2)*θ) ≤ 1/(4*K^2))
    (ai : Aligned f.N (s.A i O) K ξ) (aj : Aligned f.N (s.A j O) K ξ)
    (hi : ‖s.v i‖ ≤ K) (hj : ‖s.v j‖ ≤ K) :
    Speed s O dir i j θ (θ/2) (η*θ/4) (1/(4*K)) (1/K) := by
  intro t ht y hy x hx
  dsimp only
  intro _
  have small := disp_small (f:=f) pθ tiny unit ht hy hx
  obtain ⟨r,dr,ar⟩ := ai.move hi small
  obtain ⟨u,du,au⟩ := aj.move hj small
  apply rates dir big margin error (r:=r+u) (by linarith only [dr,du])
  rw [Flow.field,map_add]
  change ‖s.A i _ + s.A j _ - _‖ ≤ _
  rw [add_smul,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add ar au).trans_eq (by ring))

theorem budget (big : 1 ≤ K) (pθ : 0 < θ) (tiny : η ≤ 1) :
    1/(4*K)*(η*θ/4-(-(η*θ/4))) < θ/2*(1/K) := by
  have pk := zero_lt_one.trans_le big
  field_simp
  nlinarith only [mul_le_of_le_one_left pθ.le tiny,pθ]

end Voronoi.Exponent.Local
