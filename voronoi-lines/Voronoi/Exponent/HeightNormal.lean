import Voronoi.Exponent.Oblique

/-!
# The plane normal for comparable large winners

The exact normal is the scaled foot at an inner witness. The angular
margin comes from its tie with a small foot, even if the other large
label is arbitrarily close.
-/

namespace Voronoi.Exponent.Height

open Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Scale E} {X Y U V A Q M : E} {i j : Site E} {K δ r : ℝ}

theorem z_dual (s : Scale E) (Q : E) :
    z s.N (s.dual Q) = s.D⁻¹*(s.D⁻¹*z s.N Q) := by
  rw [Scale.dual,ContinuousLinearMap.smul_apply,map_smul,alt,Scale.J,s.vertical,alt]
  rfl

theorem h_dual (s : Scale E) (Q : E) :
    h s.N (s.dual Q) = s.D⁻¹ • h s.N Q := by
  rw [horizontal,z_dual,Scale.dual,ContinuousLinearMap.smul_apply,Scale.J,
    s.axis_apply,horizontal,alt]
  module

theorem plane_normal (s : Scale E) (flat : z s.N U = 0)
    (pos : 0 < z s.N Q) :
    inner ℝ (lift s.N (slope s.N Q) U s.D) (s.dual Q) = 0 := by
  apply lift_margin
  have x : h s.N U = U := by simp [horizontal,flat]
  rw [dot s.unit U (s.dual Q),flat,zero_mul,add_zero,x,h_dual,z_dual,slope,
    real_inner_smul_right,real_inner_smul_right]
  have p := s.pos
  field_simp
  ring

/-- A lower bound for the normal component after moving the
reference point and dropping the small gradient. -/
theorem normal_margin (tie : s.f j Y = s.f i Y)
    (large : ‖s.Q j Y‖ ≤ K) (small : ‖s.Q i Y‖ ≤ δ)
    (bound : ‖s.A j Y‖ ≤ K) (close : ‖s.A j Y-A‖ ≤ δ) :
    (‖j.foot (s.physical Y)-i.foot (s.physical Y)‖ / s.D)^2/2 - 2*δ*K ≤
      |inner ℝ A (s.Q j Y)| := by
  have a := (abs_real_inner_le_norm (s.Q i Y) (s.A j Y)).trans
    (mul_le_mul small bound (norm_nonneg _) ((norm_nonneg _).trans small))
  have b := (abs_real_inner_le_norm (s.A j Y-A) (s.Q j Y)).trans
    (mul_le_mul close large (norm_nonneg _) ((norm_nonneg _).trans close))
  have e := s.tie_dot j i tie
  rw [s.chord_norm,inner_sub_left,real_inner_comm (s.A j Y) (s.Q j Y)] at e
  rw [inner_sub_left] at b
  linarith only [e,(abs_le.mp a).2,(abs_le.mp b).1,
    neg_le_abs (inner ℝ A (s.Q j Y))]

/-- The gap between two Q's and the norm of the perpendicular P e
are measured in the same scaled system. -/
theorem reference_bound (tie : s.f j Y = s.f i Y)
    (pk : 0 < K) (positive : 0 ≤ r) (large : ‖s.Q j Y‖ ≤ K)
    (small : ‖s.Q i Y‖ ≤ δ) (bound : ‖s.A j Y‖ ≤ K)
    (close : ‖s.A j Y-r • A‖ ≤ δ) (upper : r ≤ K) :
    ((‖j.foot (s.physical Y)-i.foot (s.physical Y)‖ / s.D)^2/2 - 2*δ*K)/K ≤
      |inner ℝ A (s.Q j Y)| := by
  have e := normal_margin tie large small bound close
  rw [real_inner_smul_left,abs_mul,abs_of_nonneg positive] at e
  rw [div_le_iff₀ pk,mul_comm |inner ℝ A (s.Q j Y)| K]
  exact e.trans (mul_le_mul_of_nonneg_right upper (abs_nonneg _))

end Voronoi.Exponent.Height
