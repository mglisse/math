import Voronoi.Exponent.HeightNormal

/-!
# Changing the origin and the unit of length

In addition to scaling the query coordinates, §§7 and 10 translate
the input and change units. The sites are genuine lines in the new
coordinates, with the respective perpendicular offsets recomputed.
-/

namespace Voronoi.Exponent

open Height

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Site

noncomputable def inUnits (i : Site E) (O : E) (A : ℝ) : Site E where
  p := A⁻¹ • (i.foot O-O)
  u := i.u
  unit := i.unit
  orth := by
    have e := i.residual_orth O
    rw [residual,real_inner_comm] at e
    rw [real_inner_smul_left,← neg_sub,inner_neg_left,e,neg_zero,mul_zero]

noncomputable def moved (O : E) (A : ℝ) (X : E) := A⁻¹ • (X-O)

theorem inUnits_foot (i : Site E) (O : E) (A : ℝ) (X : E) :
    (i.inUnits O A).foot (moved O A X) = moved O A (i.foot X) := by
  simp only [inUnits,foot,atStation,station,moved,real_inner_smul_right,inner_sub_right]
  module

theorem inUnits_residual (i : Site E) (O : E) (A : ℝ) (X : E) :
    (i.inUnits O A).residual (moved O A X) = A⁻¹ • i.residual X := by
  rw [residual,inUnits_foot,moved,moved,← smul_sub,sub_sub_sub_cancel_right]
  rfl

theorem inUnits_gap (i j : Site E) (O : E) (A : ℝ) (X : E) :
    (i.inUnits O A).score (moved O A X) - (j.inUnits O A).score (moved O A X) =
    (i.score X-j.score X)/A^2 := by
  have e (k : Site E) : ‖(k.inUnits O A).residual (moved O A X)‖^2 =
      ‖k.residual X‖^2/A^2 := by
    rw [inUnits_residual,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,div_eq_inv_mul]
  have a := e i
  have b := e j
  rw [distance,distance] at a b
  rw [div_eq_mul_inv] at a b ⊢
  linarith only [a,b]

end Site

namespace Local

/-- The parameter A is the original vertical unit, B the original
horizontal unit. The effective anisotropy is D = B/A. -/
structure Units (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  s : Scale E
  A : ℝ
  B : ℝ
  pa : 0 < A
  pb : 0 < B
  ratio : s.D = B/A
  base : ℝ

namespace Units

variable (u : Units E)

noncomputable def O := u.base • u.s.N
noncomputable def site (i : Site E) := i.inUnits u.O u.A
noncomputable def query (X : E) := u.s.chart (Site.moved u.O u.A X)
noncomputable def score (i : Site E) (X : E) := u.s.f (u.site i) (u.query X)

theorem score_gap (i j : Site E) (X : E) :
    u.score i X-u.score j X = (i.score X-j.score X)/u.B^2 := by
  rw [score,score,Scale.f,Scale.f,query,site,site,Scale.physical_chart,
    ← sub_div,Site.inUnits_gap,u.ratio]
  have a := u.pa
  have b := u.pb
  field_simp

theorem win (i j : Site E) (X : E) :
    u.score i X < u.score j X ↔ i.score X < j.score X := by
  rw [← sub_pos,score_gap,div_pos_iff_of_pos_right (pow_pos u.pb 2),sub_pos]

theorem tie (i j : Site E) (X : E) :
    u.score i X = u.score j X ↔ i.score X = j.score X := by
  rw [← sub_eq_zero,score_gap,div_eq_zero_iff,or_iff_left (pow_ne_zero 2 u.pb.ne'),sub_eq_zero]

theorem horizontal_origin : h u.s.N u.O = 0 := by
  rw [O,map_smul,horizontal,alt,real_inner_self_eq_norm_sq,u.s.unit,one_pow,one_smul,
    sub_self,smul_zero]

theorem vertical_origin : z u.s.N u.O = u.base := by
  rw [O,map_smul,alt,real_inner_self_eq_norm_sq,u.s.unit,one_pow,smul_eq_mul,mul_one]

theorem chart (X : E) :
    u.s.chart (u.A⁻¹ • X) =
      u.B⁻¹ • h u.s.N X + (z u.s.N X / u.A) • u.s.N := by
  rw [chart_split,map_smul,map_smul,smul_smul,smul_eq_mul,div_eq_inv_mul,u.ratio]
  have a := u.pa
  have b := u.pb
  have e : (u.B/u.A)⁻¹ * u.A⁻¹ = u.B⁻¹ := by field_simp
  rw [e]

theorem coordinates (X : E) :
    u.query X =
      u.B⁻¹ • h u.s.N X + ((z u.s.N X-u.base) / u.A) • u.s.N := by
  rw [query,Site.moved,chart,map_sub,map_sub,horizontal_origin,vertical_origin,sub_zero]

theorem residual (i : Site E) (X : E) :
    u.s.A (u.site i) (u.query X) =
      u.B⁻¹ • h u.s.N (X-i.foot X) +
      ((z u.s.N X-z u.s.N (i.foot X)) / u.A) • u.s.N := by
  rw [Scale.A,query,Scale.physical_chart,site,Site.inUnits_residual,chart,
    Site.residual,map_sub (z u.s.N)]

theorem gradient (i : Site E) (X : E) :
    u.s.Q (u.site i) (u.query X) =
      u.B⁻¹ • h u.s.N (i.foot X) +
      (u.A/u.B^2 * (z u.s.N (i.foot X)-u.base)) • u.s.N := by
  rw [Scale.Q,query,Scale.physical_chart,site,Site.inUnits_foot]
  apply Eq.trans (Height.split u.s.N _).symm
  rw [h_dual,z_dual,Site.moved,map_smul,map_smul,map_sub,map_sub,horizontal_origin,
    vertical_origin,sub_zero,smul_smul,smul_eq_mul,u.ratio]
  have a := u.pa
  have b := u.pb
  congr 2 <;> field_simp

theorem vector (i : Site E) :
    u.s.v (u.site i) = h u.s.N i.u + (u.A/u.B*z u.s.N i.u) • u.s.N := by
  change u.s.J i.u = _
  rw [Scale.J,u.s.axis_apply,horizontal,alt,u.ratio,inv_div]
  module

end Units

end Local
end Voronoi.Exponent
