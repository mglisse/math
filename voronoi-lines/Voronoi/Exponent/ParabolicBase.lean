import Voronoi.Exponent.ParabolicFrame

/-!
# The gradients and transformed residuals at the base of the arc

This file verifies both estimates of (51), including the exact
change of origin when the common vertical offset is large relative
to H.
-/

namespace Voronoi.Exponent.Mixed

open Height Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N X v w e : E} {G H L K ξ δ : ℝ} {u : Units E} {i : Site E}

theorem tilt_vector (scale : u.A = u.B^2/H) (i : Site E) :
    u.s.v (u.site i) = h u.s.N i.u + rate u.s.N u.B H i • u.s.N := by
  rw [u.vector,rate,scale]
  have pb := u.pb
  congr 2
  rw [div_right_comm,pow_two,mul_div_cancel_right₀ _ pb.ne',div_mul_eq_mul_div]

theorem Nearby.tilt_bound (info : Nearby u.s.N e i u.B H ξ)
    (scale : u.A = u.B^2/H) : ‖u.s.v (u.site i)‖ ≤ 1+ξ := by
  rw [tilt_vector scale]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,u.s.unit,mul_one]
  exact add_le_add ((h_bound u.s.unit _).trans_eq i.unit) info.tilt

theorem gradient_formula (scale : u.A = u.B^2/H) (ph : 0 < H) (i : Site E) (X : E) :
    u.s.Q (u.site i) (u.query X) =
      u.B⁻¹ • h u.s.N i.p + (i.station X/u.B) • h u.s.N i.u +
      (offset u.s.N H u.base i + rate u.s.N u.B H i * (i.station X/u.B)) • u.s.N := by
  have b := u.pb
  have l : u.B⁻¹*i.station X = i.station X/u.B := by rw [div_eq_inv_mul]
  have r : u.A/u.B^2 * (z u.s.N i.p+i.station X*z u.s.N i.u-u.base) =
      offset u.s.N H u.base i + rate u.s.N u.B H i * (i.station X/u.B) := by
    rw [scale,offset,rate]
    field_simp
    ring
  rw [u.gradient,Site.foot,Site.atStation,map_add,map_add,map_smul,map_smul,
    smul_eq_mul,smul_add,smul_smul,l,r]

theorem Nearby.horizontal (info : Nearby u.s.N e i u.B H ξ)
    (ph : 0 < H) (scale : u.A = u.B^2/H)
    (unit : ‖w‖ = 1) (flat : z u.s.N w = 0)
    (bound : |G| ≤ K) :
    let a := i.station (center u w G)/u.B
    ‖u.B⁻¹ • h u.s.N i.p + a • h u.s.N i.u - planar e w‖ ≤ (K+4)*ξ := by
  have p := at_center u w G scale ph unit flat
  have st := info.station p (show ‖w-w‖ ≤ ξ by simpa using info.err) bound
  let a := i.station (center u w G)/u.B
  have b : ‖u.B⁻¹ • h u.s.N i.p‖ ≤ ξ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr u.pb),← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right (h_bound u.s.unit _) u.pb.le).trans info.off
  have z : ‖(a-inner ℝ e w) • h u.s.N i.u‖ ≤ (K+2)*ξ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((h_bound u.s.unit _).trans_eq i.unit)).trans st
  have r : ‖inner ℝ e w • (h u.s.N i.u-e)‖ ≤ ξ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (projection info.axis unit)).trans info.angle
  change ‖u.B⁻¹ • h u.s.N i.p + a • h u.s.N i.u - planar e w‖ ≤ _
  rw [show u.B⁻¹ • h u.s.N i.p + a • h u.s.N i.u - planar e w =
      u.B⁻¹ • h u.s.N i.p + ((a-inner ℝ e w) • h u.s.N i.u +
        inner ℝ e w • (h u.s.N i.u-e)) by unfold planar; module]
  exact (norm_add_le _ _).trans ((add_le_add b ((norm_add_le _ _).trans
    (add_le_add z r))).trans_eq (by ring))

theorem Nearby.gradient (info : Nearby u.s.N e i u.B H ξ)
    (ph : 0 < H) (scale : u.A = u.B^2/H)
    (unit : ‖w‖ = 1) (flat : z u.s.N w = 0)
    (bound : |G| ≤ K) (tiny : (K+2)*ξ ≤ 1)
    (close : |offset u.s.N H u.base i-L| ≤ δ) :
    ‖u.s.Q (u.site i) (base u w G) - Mixed.gradient u.s.N w e L‖ ≤ (K+6)*ξ+δ := by
  have p := at_center u w G scale ph unit flat
  have sc := info.station p (show ‖w-w‖ ≤ ξ by simpa using info.err) bound
  have st := (square_error (projection info.axis unit) sc tiny).1
  have tilt := mul_le_mul info.tilt st (abs_nonneg _) info.err
  rw [← abs_mul] at tilt
  rw [← query_center u w G scale ph unit flat,gradient_formula scale ph,Mixed.gradient,
    add_sub_add_comm,← sub_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,u.s.unit,mul_one]
  have h := info.horizontal ph scale unit flat bound
  dsimp only at h
  rw [abs_le] at close tilt
  rw [show ∀ x y z : ℝ, x + |y| ≤ z ↔ |y| ≤ z-x by
    intros; exact (le_sub_iff_add_le'.symm),abs_le]
  constructor <;> linarith only [h,close.1,close.2,tilt.1,tilt.2]

theorem contracted (u : Units E) (w : E) (L : ℝ) (flat : z u.s.N e = 0) :
    u.s.P (u.s.P (gradient u.s.N w e L)) =
      planar e w + (u.s.D^2*L) • u.s.N := by
  have n : inner ℝ u.s.N (gradient u.s.N w e L) = L := by
    rw [gradient,planar,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      ← alt u.s.N e,flat,real_inner_self_eq_norm_sq,u.s.unit,one_pow,mul_zero,
      zero_add,mul_one]
  rw [Scale.P,u.s.compose,u.s.axis_apply,n,gradient]
  module

theorem residual_estimate (u : Units E) (w : E) (L G : ℝ) (flat : z u.s.N e = 0)
    (i : Site E) :
    ‖u.s.A (u.site i) (base u w G) - residual u.s.N w e G‖ ≤
      ‖u.s.Q (u.site i) (base u w G) - gradient u.s.N w e L‖ +
      (|u.base/u.A| + u.s.D^2*|L|) := by
  let Q := u.s.Q (u.site i) (base u w G)
  let R := gradient u.s.N w e L
  have exact' : u.s.A (u.site i) (base u w G) - residual u.s.N w e G =
      -(u.s.P (u.s.P (Q-R))) - (u.base/u.A+u.s.D^2*L) • u.s.N := by
    rw [Scale.residual,map_sub,map_sub]
    change base u w G-u.s.P (u.s.P Q)-_ =
      -(u.s.P (u.s.P Q)-u.s.P (u.s.P (gradient u.s.N w e L)))-_
    rw [contracted u w L flat,residual,base]
    module
  rw [exact']
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,norm_smul,Real.norm_eq_abs,u.s.unit,mul_one]
  refine add_le_add ((u.s.contract _).trans (u.s.contract _)) ?_
  have b := abs_add_le (u.base/u.A) (u.s.D^2*L)
  rw [abs_mul,abs_of_nonneg (sq_nonneg u.s.D)] at b
  exact b

theorem scale_ratio (u : Units E) (ph : 0 < H) (scale : u.A = u.B^2/H) :
    u.s.D = H/u.B := by
  rw [u.ratio,scale]
  have p := u.pb
  field_simp

theorem Nearby.residual (info : Nearby u.s.N e i u.B H ξ)
    (ph : 0 < H) (scale : u.A = u.B^2/H)
    (unit : ‖w‖ = 1) (flat : z u.s.N w = 0) (hor : z u.s.N e = 0)
    (bound : |G| ≤ K) (tiny : (K+2)*ξ ≤ 1)
    (close : |offset u.s.N H u.base i-L| ≤ δ)
    (cap : H/u.B ≤ ξ) (shift : |u.base|/u.B ≤ ξ) (size : |L| ≤ K) :
    ‖u.s.A (u.site i) (base u w G) - Mixed.residual u.s.N w e G‖ ≤
      (K+6)*ξ+δ+(1+K)*ξ^2 := by
  rw [← scale_ratio u ph scale] at cap
  have p : |u.base/u.A| ≤ ξ^2 := by
    have e : u.base/u.A = u.base/u.B*u.s.D := by
      rw [u.ratio]
      have a := u.pa
      have b := u.pb
      field_simp
    rw [e,abs_mul,abs_div,abs_of_pos u.pb,abs_of_pos u.s.pos,pow_two]
    exact mul_le_mul shift cap u.s.pos.le info.err
  have q := mul_le_mul (pow_le_pow_left₀ u.s.pos.le cap 2) size (abs_nonneg _) (sq_nonneg ξ)
  exact (residual_estimate u w L G hor i).trans
    (add_le_add (info.gradient ph scale unit flat bound tiny close)
      (by linarith only [p,q]))

end Voronoi.Exponent.Mixed
