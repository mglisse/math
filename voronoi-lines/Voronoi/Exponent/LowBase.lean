import Voronoi.Exponent.HighBlock
import Voronoi.Exponent.Arc

/-!
# A common test height on a terminal diameter band

Normalize one witness X at the lower end of the interval. Any edge
has a witness Y at each height z(X)+tA. Only horizontal box error
remains in the arc condition, even at t = 0.
-/

namespace Voronoi.Exponent.Tall

open Height Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N X Y Q : E} {i j : Site E} {H K P ξ t : ℝ} {u : Units E}

structure Low (u : Units E) (X : E) (H K ξ : ℝ) : Prop where
  width : u.B = 1
  big : 1 ≤ K
  ph : 0 < H
  hor : ‖h u.s.N X‖ ≤ K
  lo : 0 ≤ z u.s.N X
  hi : z u.s.N X ≤ H
  gap : u.A*(5*K^2/H) ≤ ξ
  first : (z u.s.N X+3*K)/u.A ≤ ξ
  tilt : u.A*(K/H) ≤ 1

theorem Low.arc (l : Low u X H K ξ) (ht : z u.s.N Y = z u.s.N X+t*u.A)
    (box : ‖h u.s.N Y-h u.s.N X‖ ≤ ξ) :
    Arc (u.query X) u.s.N 0 (u.query Y) t ξ := by
  have a : (z u.s.N Y-u.base)/u.A = (z u.s.N X-u.base)/u.A+t := by
    rw [ht]
    have := u.pa
    field_simp
    ring
  unfold Arc
  rw [u.coordinates,u.coordinates,l.width,inv_one,one_smul,one_smul,a,add_smul,
    smul_zero,add_zero,← add_assoc,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  exact box

theorem Low.vector (l : Low u X H K ξ) (d : Data u.s.N i u.base H K) :
    ‖u.s.v (u.site i)‖ ≤ 2 := by
  rw [u.vector,l.width,div_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos u.pa,u.s.unit,mul_one]
  linarith only [(mul_le_mul_of_nonneg_left d.tilt u.pa.le).trans l.tilt,
    (h_bound u.s.unit _).trans_eq i.unit]

theorem Low.vertical (l : Low u X H K ξ) (d : Data u.s.N i u.base H K) :
    |u.A*(z u.s.N (i.foot X)-u.base)| ≤ ξ ∧
    |(z u.s.N X-z u.s.N (i.foot X))/u.A| ≤ ξ := by
  obtain ⟨b,h⟩ := d.low u.s.unit l.ph l.hor l.lo l.hi
  rw [abs_mul,abs_div,abs_of_pos u.pa]
  exact ⟨(mul_le_mul_of_nonneg_left b u.pa.le).trans l.gap,
    (div_le_div_of_nonneg_right ((abs_sub _ _).trans
      (add_le_add (abs_of_nonneg l.lo).le h)) u.pa.le).trans l.first⟩

theorem foot_box (unit : ‖N‖ = 1) (ht : z N Y = z N X)
    (box : ‖h N Y-h N X‖ ≤ ξ) (near : ‖h N (i.foot Y)-Q‖ ≤ ξ) :
    ‖h N (i.foot X)-Q‖ ≤ 2*ξ := by
  have a := station_change unit i X Y
  rw [map_sub,map_sub,ht,sub_self,abs_zero,mul_zero,add_zero,norm_sub_rev] at a
  have p : ‖h N (i.foot X)-h N (i.foot Y)‖ ≤ ξ := by
    rw [← map_sub,Site.foot,Site.foot,Site.atStation,Site.atStation,
      add_sub_add_left_eq_sub,← sub_smul,map_smul,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((h_bound unit _).trans_eq
      i.unit)).trans (a.trans box)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (h N (i.foot Y)) _).trans (by linarith only [p,near])

theorem Low.at_base (l : Low u X H K ξ) (d : Data u.s.N i u.base H K)
    (b : ‖h u.s.N (i.foot X)-Q‖ ≤ 2*ξ) :
    ‖u.s.Q (u.site i) (u.query X)-Q‖ ≤ 3*ξ ∧
    ‖u.s.A (u.site i) (u.query X)-(h u.s.N X-Q)‖ ≤ 3*ξ := by
  obtain ⟨g,f⟩ := l.vertical d
  rw [u.gradient,u.residual,l.width,inv_one,one_pow,div_one,one_smul,one_smul,
    map_sub,add_sub_right_comm,add_sub_right_comm (h u.s.N X-h u.s.N (i.foot X)),
    sub_sub_sub_cancel_left]
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,u.s.unit,mul_one]
    linarith only [g,b]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev,norm_smul,Real.norm_eq_abs,u.s.unit,mul_one]
    linarith only [f,b]

theorem shifted_skew (u : Units E) (X : E) (ne : i.foot X ≠ j.foot X) :
    (u.site i).foot (u.s.physical (u.query X)) ≠
    (u.site j).foot (u.s.physical (u.query X)) := by
  rw [Units.query,Scale.physical_chart,Units.site,Units.site,Site.inUnits_foot,
    Site.inUnits_foot,Site.moved,Site.moved]
  intro eq
  exact ne (sub_left_inj.mp (smul_right_injective E (inv_ne_zero u.pa.ne') eq))

end Voronoi.Exponent.Tall
