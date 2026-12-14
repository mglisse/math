import Voronoi.Exponent.Geometry

/-!
# Anisotropic query scaling

This formalizes (16) and (17) of EXPONENT.md for a specified vertical
unit vector. The map P contracts the vertical direction by D, so the
query map is P/D and the score gradient transforms by its dual.
-/

namespace Voronoi.Exponent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Scale (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  N : E
  unit : ‖N‖ = 1
  D : ℝ
  pos : 0 < D
  small : D ≤ 1

namespace Scale

variable (s : Scale E)

noncomputable def axis (d : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (d-1) • (innerSL ℝ s.N).smulRight s.N

noncomputable def P := s.axis s.D
noncomputable def J := s.axis s.D⁻¹
noncomputable def chart : E →L[ℝ] E := s.D⁻¹ • s.P
noncomputable def physical : E →L[ℝ] E := s.D • s.J
noncomputable def dual : E →L[ℝ] E := s.D⁻¹ • s.J

theorem axis_apply (d : ℝ) (X : E) :
    s.axis d X = X + ((d-1) * inner ℝ s.N X) • s.N := by
  simp [axis,innerSL_apply_apply,smul_smul]

theorem symmetric (d : ℝ) (X Y : E) : inner ℝ (s.axis d X) Y = inner ℝ X (s.axis d Y) := by
  rw [axis_apply,axis_apply,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm X s.N]
  ring

theorem vertical (d : ℝ) (X : E) :
    inner ℝ s.N (s.axis d X) = d * inner ℝ s.N X := by
  rw [axis_apply,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,s.unit]
  ring

theorem compose (d e : ℝ) (X : E) : s.axis d (s.axis e X) = s.axis (d*e) X := by
  rw [axis_apply,vertical,axis_apply,axis_apply]
  module

@[simp] theorem PJ (X : E) : s.P (s.J X) = X := by
  rw [P,J,compose,mul_inv_cancel₀ s.pos.ne',axis_apply]
  simp

@[simp] theorem JP (X : E) : s.J (s.P X) = X := by
  rw [P,J,compose,inv_mul_cancel₀ s.pos.ne',axis_apply]
  simp

theorem dotP (X Y : E) : inner ℝ (s.P X) Y = inner ℝ X (s.P Y) := s.symmetric _ _ _
theorem dotJ (X Y : E) : inner ℝ (s.J X) Y = inner ℝ X (s.J Y) := s.symmetric _ _ _

theorem contract (X : E) : ‖s.P X‖ ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [P,axis_apply,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    s.unit,mul_one,sq_abs,real_inner_comm X s.N]
  have e := pow_le_pow_left₀ s.pos.le s.small 2
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (inner ℝ X s.N))]

theorem contract_reverse (X : E) : ‖X‖ ≤ ‖s.J X‖ := by simpa using s.contract (s.J X)

@[simp] theorem chart_physical (Y : E) : s.chart (s.physical Y) = Y := by
  simp [chart,physical,smul_smul,s.pos.ne']

@[simp] theorem physical_chart (X : E) : s.physical (s.chart X) = X := by
  simp [chart,physical,smul_smul,s.pos.ne']

theorem pairing (X Y : E) :
    inner ℝ (s.dual X) (s.chart Y) = inner ℝ X Y / s.D^2 := by
  simp only [dual,chart,ContinuousLinearMap.smul_apply,real_inner_smul_left,
    real_inner_smul_right,dotJ,JP]
  ring

theorem dualP (X : E) : s.P (s.dual X) = s.D⁻¹ • X := by simp [dual]

theorem scaled_norm (X : E) : ‖s.P (s.dual X)‖ = ‖X‖ / s.D := by
  rw [dualP,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.pos),div_eq_inv_mul]

/-- At a comparison zero the dual chord is transverse to the kernel
of the limiting contraction, uniformly as D tends to zero. -/
theorem transverse {X A : E} (orth : inner ℝ X A = 0) :
    ‖X‖*|inner ℝ s.N A| ≤ 2*‖s.P X‖*‖A‖ := by
  let k := (s.D-1) * inner ℝ s.N X
  have eq : s.P X = X + k • s.N := s.axis_apply _ _
  have g : |k| * |inner ℝ s.N A| ≤ ‖s.P X‖*‖A‖ := by
    have d := abs_real_inner_le_norm (s.P X) A
    rw [eq,inner_add_left,orth,zero_add,real_inner_smul_left,abs_mul,← eq] at d
    exact d
  have d := norm_sub_le (s.P X) (k • s.N)
  rw [eq,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,s.unit,mul_one,← eq] at d
  have a := abs_real_inner_le_norm s.N A
  rw [s.unit,one_mul] at a
  linarith only [g,mul_le_mul_of_nonneg_right d (abs_nonneg (inner ℝ s.N A)),
    mul_le_mul_of_nonneg_left a (norm_nonneg (s.P X))]

noncomputable def v (i : Site E) := s.J i.u
noncomputable def Q (i : Site E) (Y : E) := s.dual (i.foot (s.physical Y))
noncomputable def A (i : Site E) (Y : E) := s.chart (i.residual (s.physical Y))
noncomputable def f (i : Site E) (Y : E) := i.score (s.physical Y) / s.D^2

@[simp] theorem Pv (i : Site E) : s.P (s.v i) = i.u := s.PJ _
@[simp] theorem normPv (i : Site E) : ‖s.P (s.v i)‖ = 1 := by rw [Pv,i.unit]

theorem v_lower (i : Site E) : 1 ≤ ‖s.v i‖ := by
  simpa only [s.normPv] using s.contract (s.v i)

theorem vA (i j : Site E) (Y : E) :
    inner ℝ (s.v j) (s.A i Y) =
      s.D⁻¹ * inner ℝ j.u (j.foot (s.physical Y)-i.foot (s.physical Y)) := by
  have diff : j.foot (s.physical Y) - i.foot (s.physical Y) =
      i.residual (s.physical Y)-j.residual (s.physical Y) := by
    unfold Site.residual; abel
  rw [diff,inner_sub_right,j.residual_orth,sub_zero]
  simp [v,A,chart,dotJ,real_inner_smul_right]

@[simp] theorem vA_self (i : Site E) (Y : E) : inner ℝ (s.v i) (s.A i Y) = 0 := by
  rw [s.vA,sub_self,inner_zero_right,mul_zero]

theorem chord (i j : Site E) (Y : E) :
    s.P (s.Q i Y - s.Q j Y) =
      s.D⁻¹ • (i.foot (s.physical Y)-j.foot (s.physical Y)) := by
  rw [Q,Q,← map_sub,dualP]

theorem chord_norm (i j : Site E) (Y : E) :
    ‖s.P (s.Q i Y - s.Q j Y)‖ = ‖i.foot (s.physical Y)-j.foot (s.physical Y)‖ / s.D := by
  rw [Q,Q,← map_sub,scaled_norm]

theorem vA_bound (i j : Site E) (Y : E) :
    |inner ℝ (s.v j) (s.A i Y)| ≤ ‖s.Q i Y - s.Q j Y‖ := by
  apply le_trans _ (s.contract (s.Q i Y - s.Q j Y))
  rw [vA,chord_norm,abs_mul,abs_of_pos (inv_pos.mpr s.pos),div_eq_inv_mul,norm_sub_rev]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr s.pos).le
  simpa only [j.unit,one_mul] using abs_real_inner_le_norm j.u
    (j.foot (s.physical Y) - i.foot (s.physical Y))

theorem gap (i j : Site E) (Y : E) :
    s.f i Y - s.f j Y = inner ℝ (s.Q i Y - s.Q j Y) (s.A i Y + s.A j Y)/2 := by
  rw [Q,Q,← map_sub,A,A,← map_add,pairing,f,f,← sub_div,Site.gap]
  ring

theorem tie_dot (i j : Site E) {Y : E} (tie : s.f i Y = s.f j Y) :
    inner ℝ (s.Q i Y - s.Q j Y) (s.A i Y) = -‖s.P (s.Q i Y - s.Q j Y)‖^2/2 := by
  have eq := (div_left_inj' (pow_ne_zero 2 s.pos.ne')).mp tie
  rw [chord_norm,Q,Q,← map_sub,A,pairing,i.tie_dot j _ eq]
  ring

theorem tie_transverse (i j : Site E) {Y : E} (tie : s.f i Y = s.f j Y) :
    ‖s.Q i Y - s.Q j Y‖ * |inner ℝ s.N (s.A i Y + s.A j Y)| ≤
      2*(‖i.foot (s.physical Y)-j.foot (s.physical Y)‖ / s.D)*‖s.A i Y + s.A j Y‖ := by
  rw [← s.chord_norm]
  apply s.transverse
  linarith only [s.gap i j Y,tie]

theorem station (i : Site E) (Y : E) :
    i.station (s.physical Y) = s.D*inner ℝ (s.v i) Y := by
  simp [physical,Site.station,v,dotJ,real_inner_smul_right]

theorem formula (i : Site E) (Y : E) :
    s.f i Y = inner ℝ (s.dual i.p) Y - ‖i.p‖^2/(2*s.D^2) + (inner ℝ (s.v i) Y)^2/2 := by
  rw [f,Site.score,station]
  simp only [physical,dual,ContinuousLinearMap.smul_apply,real_inner_smul_right,
    real_inner_smul_left,dotJ]
  have h := s.pos
  field_simp

theorem gradient (i : Site E) (Y : E) :
    s.Q i Y = s.dual i.p + (inner ℝ (s.v i) Y) • s.v i := by
  rw [Q,Site.foot,Site.atStation,station,map_add,map_smul]
  simp only [dual,v,ContinuousLinearMap.smul_apply,smul_smul]
  rw [mul_comm s.D, mul_assoc, mul_inv_cancel₀ s.pos.ne',mul_one]

theorem residual (i : Site E) (Y : E) :
    s.A i Y = Y - s.P (s.P (s.Q i Y)) := by
  rw [A,Site.residual,map_sub,chart_physical,Q,dualP,map_smul]
  rfl

theorem gradient_shift (i : Site E) (Y Z : E) :
    s.Q i (Y+Z) = s.Q i Y + (inner ℝ (s.v i) Z) • s.v i := by
  rw [gradient,gradient,inner_add_right,add_smul,add_assoc]

theorem score_shift (i : Site E) (Y Z : E) :
    s.f i (Y+Z) = s.f i Y + inner ℝ (s.Q i Y) Z + (inner ℝ (s.v i) Z)^2/2 := by
  rw [formula,formula,gradient,inner_add_right,inner_add_right,inner_add_left,
    real_inner_smul_left]
  ring

theorem score_deriv (i : Site E) {p : ℝ → E} {t : ℝ} {w : E}
    (h : HasDerivAt p w t) :
    HasDerivAt (fun z => s.f i (p z)) (inner ℝ (s.Q i (p t)) w) t := by
  have hp := HasDerivAt.inner ℝ (hasDerivAt_const t (s.dual i.p)) h
  have hu := HasDerivAt.inner ℝ (hasDerivAt_const t (s.v i)) h
  have d := (hp.sub_const (‖i.p‖^2/(2*s.D^2))).add ((hu.pow 2).div_const 2)
  convert d using 1
  · funext z; exact s.formula i _
  · rw [gradient,inner_add_left,real_inner_smul_left]
    simp
    ring

theorem gap_deriv (i j : Site E) {p : ℝ → E} {t : ℝ} {w : E}
    (h : HasDerivAt p w t) :
    HasDerivAt (fun z => s.f i (p z) - s.f j (p z))
      (inner ℝ (s.Q i (p t) - s.Q j (p t)) w) t := by
  rw [inner_sub_left]
  exact (s.score_deriv i h).sub (s.score_deriv j h)

/-- Push forward a physical integral curve. -/
theorem push {b c : Site E} {p : ℝ → E} (h : Flow.Solves b c p) (t : ℝ) :
    HasDerivAt (fun z => s.chart (p z))
      (s.A b (s.chart (p t)) + s.A c (s.chart (p t))) t := by
  rw [A,A,physical_chart,← map_add]
  exact s.chart.hasFDerivAt.comp_hasDerivAt t (h t)

/-- The scaled derivative at a triple tie uses the contracted chord
vectors, where the bottom singular value D may be arbitrarily small. -/
theorem outside (i b c : Site E) (Y : E) (tie : s.f i Y = s.f b Y) :
    inner ℝ (s.Q i Y - s.Q b Y) (s.A b Y + s.A c Y) =
      inner ℝ (s.P (s.Q i Y - s.Q b Y)) (s.P (s.Q i Y - s.Q c Y)) := by
  have zero := s.gap i b Y
  rw [tie,sub_self] at zero
  have ide : s.A c Y - s.A i Y = s.P (s.P (s.Q i Y - s.Q c Y)) := by
    rw [residual,residual,map_sub,map_sub]
    abel
  rw [s.dotP,← ide,inner_sub_right,inner_add_right]
  rw [inner_add_right] at zero
  linarith

end Scale

end Voronoi.Exponent
