import Voronoi.Exponent.NormalGroups

/-!
# Simultaneous localization, equation (26)

Only a fixed cap on d/r is needed. The chosen constants work
unchanged for any smaller cap. Pairwise score ties also control
the vertical differences of perpendicular offsets.
-/

namespace Voronoi.Exponent

open Height

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N X : E} {i j : Site E} {K M d r : ℝ}

theorem Site.sizes (i : Site E) (X : E) :
    ‖i.p‖ ≤ ‖i.foot X‖ ∧ |i.station X| ≤ ‖i.foot X‖ := by
  have eq := i.station_norm (i.station X)
  rw [← Site.foot] at eq
  constructor
  · nlinarith only [eq,sq_nonneg (i.station X),norm_nonneg i.p,norm_nonneg (i.foot X)]
  · nlinarith only [eq,sq_nonneg ‖i.p‖,sq_abs (i.station X),abs_nonneg (i.station X),
      norm_nonneg (i.foot X)]

theorem Site.tilt (unit : ‖N‖ = 1) (pz : 0 < z N X) (i : Site E) :
    |z N i.u| ≤ (‖i.foot X‖ + ‖h N X‖)/z N X := by
  rw [le_div_iff₀ pz,← abs_of_pos pz,← abs_mul]
  have e : z N i.u*z N X = i.station X - inner ℝ (h N i.u) (h N X) := by
    rw [Site.station,dot unit,add_sub_cancel_left]
  rw [e]
  have a := (abs_real_inner_le_norm (h N i.u) (h N X)).trans
    (mul_le_mul_of_nonneg_right ((h_bound unit _).trans_eq i.unit) (norm_nonneg _))
  rw [one_mul] at a
  exact (abs_sub _ _).trans (add_le_add (i.sizes X).2 a)

structure Localized (N X : E) (i : Site E) (d r K : ℝ) : Prop where
  alt : 0 < z N X
  height : |z N X/r-1| ≤ K*d/r
  hor : ‖h N X‖ ≤ K*d
  foot : ‖i.foot X‖ ≤ K*d
  base : ‖i.p‖ ≤ K*d
  station : |i.station X| ≤ K*d
  tilt : |z N i.u| ≤ K*d/z N X

namespace Grouping

theorem localized (unit : ‖N‖ = 1) (pr : 0 < r)
    (q : ‖i.foot X‖ ≤ 201*d) (offset : ‖i.residual X-r • N‖ ≤ (2*M+1)*d)
    (cap : (2*M+202)*d ≤ r/2) (large : 0 ≤ M) :
    Localized N X i d r (2*M+403) := by
  have pd : 0 ≤ d := by linarith only [norm_nonneg (i.foot X),q]
  have a : ‖X-r • N‖ ≤ (2*M+202)*d := by
    have e := norm_add_le (i.residual X-r • N) (i.foot X)
    rw [Site.residual,sub_right_comm,sub_add_cancel] at e
    rw [Site.residual,sub_right_comm] at offset
    linarith only [e,q,offset]
  have height := (offset_height unit X r).trans a
  have hor := (offset_horizontal unit X r).trans a
  have pz : 0 < z N X := by linarith only [(abs_le.mp height).1,pr,cap]
  have q' : ‖i.foot X‖ ≤ (2*M+403)*d :=
    by linarith only [q,mul_nonneg large pd,pd]
  refine ⟨pz,?_,by linarith only [hor,pd],q',(i.sizes _).1.trans q',
    (i.sizes _).2.trans q',(i.tilt unit pz).trans ?_⟩
  · rw [← div_self pr.ne',← sub_div,abs_div,abs_of_pos pr]
    exact div_le_div_of_nonneg_right (by linarith only [pd,height]) pr.le
  · exact div_le_div_of_nonneg_right (by linarith only [hor,q]) pz.le

end Grouping

theorem Localized.high (l : Localized N X i d r K) : Tall.High N i X (z N X) (K*d) :=
  ⟨le_rfl,l.hor,l.foot,l.tilt⟩

theorem Localized.vertical (a : Localized N X i d r K) (b : Localized N X j d r K)
    (unit : ‖N‖ = 1) (tie : i.score X = j.score X) :
    |z N i.p-z N j.p| ≤ 3*K^2*d^2/z N X := by
  rw [mul_assoc,← mul_pow]
  exact (a.high.data b.high unit a.alt tie.ge tie.le).level

end Voronoi.Exponent
