import Voronoi.Exponent.BoundedTerminal

/-!
# Contact bounds in a thin chart

The perpendicular offsets of all the winners can have an arbitrary
common vertical component. Only differences on scale D² are needed.
-/

namespace Voronoi.Exponent

open Set Finset Local Height Nearest

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {s : Scale E} {C K P D : ℝ} {i : Finset S.label} {X : E} {a : Site E}

namespace Scale

theorem chart_z (s : Scale E) (X : E) : z s.N (s.chart X) = z s.N X := by
  rw [chart_split,map_add,map_smul,Height.right s.unit,smul_zero,zero_add,map_smul,alt s.N s.N,
    real_inner_self_eq_norm_sq,s.unit,one_pow,smul_eq_mul,mul_one]

theorem chart_h (s : Scale E) (X : E) : h s.N (s.chart X) = s.D⁻¹ • h s.N X := by
  rw [horizontal,chart_z,chart_split,add_sub_cancel_right]

theorem chart_size (s : Scale E) (X : E) :
    ‖s.chart X‖ ≤ ‖h s.N X‖/s.D + |z s.N X| := by
  rw [chart_split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.pos),Real.norm_eq_abs,
    s.unit,mul_one,div_eq_inv_mul]

theorem chart_low (s : Scale E) (X : E) : ‖h s.N X‖/s.D ≤ ‖s.chart X‖ := by
  have a := h_bound s.unit (s.chart X)
  rwa [chart_h,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.pos),
    ← div_eq_inv_mul] at a

theorem direction_size (tilt : |z s.N a.u| ≤ C*s.D) : ‖s.v a‖ ≤ 1+C := by
  have eq : s.v a = h s.N a.u + (s.D⁻¹*z s.N a.u) • s.N := by
    rw [v,J,s.axis_apply,horizontal,alt]; module
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add ((h_bound s.unit _).trans_eq a.unit) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr s.pos),s.unit,mul_one,
    ← div_eq_inv_mul,div_le_iff₀ s.pos]
  exact tilt

theorem dual_size (foot : ‖X‖ ≤ C*s.D) (altitude : |z s.N X-P| ≤ C*s.D^2) :
    ‖s.dual X-(P/s.D^2) • s.N‖ ≤ 2*C := by
  have eq : s.dual X-(P/s.D^2) • s.N =
      s.D⁻¹ • h s.N X + ((z s.N X-P)/s.D^2) • s.N := by
    rw [← split s.N (s.dual X),h_dual,z_dual,add_sub_assoc,← sub_smul]
    congr 2
    ring
  rw [eq,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.pos),← div_eq_inv_mul,
      div_le_iff₀ s.pos]
    exact (h_bound s.unit _).trans foot
  · rw [norm_smul,Real.norm_eq_abs,s.unit,mul_one,abs_div,abs_of_nonneg (sq_nonneg s.D),
      div_le_iff₀ (sq_pos_of_pos s.pos)]
    exact altitude

end Scale

namespace Local

structure Thin (S : Sample E χ) (s : Scale E) (C P : ℝ) (i : Finset S.label) : Prop where
  mem : i ∈ S.M
  big : 1 ≤ C
  diam : s.D ≤ C*S.d i
  horizontal : ‖S.W s.N i‖ ≤ C*s.D
  vertical : |S.Z s.N i| ≤ C
  foot : ∀ x ∈ i, ‖S.Q i x‖ ≤ C*s.D
  altitude : ∀ x ∈ i, |z s.N (S.Q i x)-P| ≤ C*s.D^2
  tilt : ∀ x ∈ i, |z s.N (S.L x).u| ≤ C*s.D
  depth : ∀ x ∈ i, 1/C ≤ |S.Z s.N i-z s.N (S.Q i x)|

theorem Thin.contacts (t : Thin S s C P i) :
    ContactBounds S s ((P/s.D^2) • s.N) (4*C) i := by
  have p := zero_lt_one.trans_le t.big
  have large : 1/(4*C) ≤ 1/C := one_div_le_one_div_of_le p (by linarith only [p])
  have upright (x) (hx : x ∈ i) : 1/(4*C) ≤ |inner ℝ s.N (S.res s i x)| := by
    rw [← alt,Sample.res_eq,Scale.chart_z,Site.residual,map_sub]
    exact large.trans (t.depth _ hx)
  have size : ‖S.Y s i‖ ≤ 2*C := (s.chart_size _).trans
    ((add_le_add ((div_le_iff₀ s.pos).mpr t.horizontal) t.vertical).trans_eq (two_mul _).symm)
  refine ⟨t.mem,by linarith only [t.big],size.trans (by linarith only [p]),?_,?_,?_,?_,
    .inr upright,?_⟩
  · intro x hx
    rw [Sample.grad_eq]
    exact (Scale.dual_size (t.foot x hx) (t.altitude x hx)).trans (by linarith only [p])
  · intro x hx
    exact (upright _ hx).trans (z_bound s.unit _)
  · intro x hx
    rw [Sample.res_eq,Site.residual,map_sub]
    have a : ‖s.chart (S.Q i x)‖ ≤ C := by
      rw [Scale.chart,ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr s.pos),← div_eq_inv_mul,div_le_iff₀ s.pos]
      exact (s.contract _).trans (t.foot _ hx)
    exact (norm_sub_le _ _).trans ((add_le_add size a).trans (by linarith only [p]))
  · intro x hx
    exact (Scale.direction_size (t.tilt _ hx)).trans (by linarith only [t.big])
  · intro x _
    apply far_chord _ t.mem _ x
    rw [le_div_iff₀ s.pos,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [t.diam,s.pos]

end Local
end Voronoi.Exponent
