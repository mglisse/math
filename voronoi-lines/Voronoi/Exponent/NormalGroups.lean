import Voronoi.Exponent.GroupLink
import Voronoi.Exponent.HighBlock

/-!
# Outer annuli in the tree of unit residuals

At an outer occurrence the true polar angle and the distance l
between group representatives are comparable. The free multiplier
on the widths gives any desired small constant in (9).
-/

namespace Voronoi.Exponent.Grouping

open Height

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N X Y : E} {i : Site E} {M d r l δ : ℝ}

theorem offset_height (unit : ‖N‖ = 1) (Y : E) (r : ℝ) :
    |z N Y - r| ≤ ‖Y-r • N‖ := by
  simpa only [map_sub,map_smul,alt N N,real_inner_self_eq_norm_sq,unit,one_pow,
    smul_eq_mul,mul_one] using z_bound unit (Y-r • N)

theorem offset_horizontal (unit : ‖N‖ = 1) (Y : E) (r : ℝ) :
    ‖h N Y‖ ≤ ‖Y-r • N‖ := by
  have eq : h N N = 0 := by
    rw [horizontal,alt,real_inner_self_eq_norm_sq,unit,one_pow,one_smul,sub_self]
  simpa only [map_sub,map_smul,eq,smul_zero,sub_zero] using h_bound unit (Y-r • N)

theorem horizontal_lower (unit : ‖N‖ = 1) (pr : 0 < r)
    (len : ‖Y‖ = r) (small : ‖Y-r • N‖ ≤ r) : ‖Y-r • N‖ ≤ 2*‖h N Y‖ := by
  have lower : 0 ≤ z N Y := by linarith only [(abs_le.mp (offset_height unit Y r)).1,small]
  have upper : z N Y ≤ r := (le_abs_self _).trans ((z_bound unit _).trans_eq len)
  have size := normSq unit Y
  rw [len] at size
  have sq : ‖Y-r • N‖^2 ≤ 2*‖h N Y‖^2 := by
    rw [norm_sub_sq_real,len,norm_smul,Real.norm_eq_abs,abs_of_pos pr,unit,
        real_inner_smul_right,real_inner_comm,← alt N Y]
    linarith only [size,mul_le_mul_of_nonneg_right upper lower]
  nlinarith only [sq,norm_nonneg (h N Y),sq_nonneg ‖h N Y‖]

structure Angle (N X : E) (i : Site E) (l r δ : ℝ) : Prop where
  low : r/2 ≤ z N X
  high : z N X ≤ 2*r
  wide : r*l/4 ≤ ‖h N X‖
  narrow : ‖h N X‖ ≤ 2*r*l
  small : ‖i.foot X‖ ≤ δ*‖h N X‖
  lower : l/8 ≤ ‖h N X‖/z N X
  upper : ‖h N X‖/z N X ≤ 4*l

theorem angle (unit : ‖N‖ = 1) (pr : 0 < r) (pl : 0 < l) (sl : l ≤ 1/4)
    (pd : 0 < δ) (sd : δ ≤ 1) (win : ‖i.residual X‖ = r)
    (lower : 9*r*l/10 ≤ ‖i.residual X-r • N‖)
    (upper : ‖i.residual X-r • N‖ ≤ 11*r*l/10)
    (q : ‖i.foot X‖ ≤ δ*(r*l)/8) : Angle N X i l r δ := by
  have rl := mul_le_mul_of_nonneg_left sl pr.le
  have pq : ‖i.foot X‖ ≤ r*l/8 := by
    linarith only [q,mul_le_mul_of_nonneg_right sd (mul_pos pr pl).le]
  have a : ‖X-r • N‖ ≤ 5*r*l/4 := by
    have e := norm_add_le (i.residual X-r • N) (i.foot X)
    rw [Site.residual,sub_right_comm,sub_add_cancel] at e
    rw [Site.residual,sub_right_comm] at upper
    linarith only [upper,pq,e,mul_pos pr pl]
  have alt' := abs_le.mp ((offset_height unit _ _).trans a)
  have low : r/2 ≤ z N X := by linarith only [alt'.1,rl,pr]
  have high : z N X ≤ 2*r := by linarith only [alt'.2,rl,pr]
  have pz : 0 < z N X := by linarith
  have wide : r*l/4 ≤ ‖h N X‖ := by
    have e := horizontal_lower unit pr win (by linarith only [upper,rl,pr])
    have b : ‖h N (i.residual X)‖ ≤ ‖h N X‖+‖i.foot X‖ := by
      rw [Site.residual,map_sub]
      exact (norm_sub_le _ _).trans (add_le_add_right (h_bound unit _) _)
    linarith only [lower,e,pq,b,mul_pos pr pl]
  have narrow : ‖h N X‖ ≤ 2*r*l := by
    linarith only [offset_horizontal unit X r,a,mul_pos pr pl]
  refine ⟨low,high,wide,narrow,?_,(le_div_iff₀ pz).mpr ?_,(div_le_iff₀ pz).mpr ?_⟩
  · linarith only [q,mul_le_mul_of_nonneg_left wide pd.le,mul_pos pd (mul_pos pr pl)]
  · linarith only [wide,mul_le_mul_of_nonneg_left high pl.le]
  · linarith only [narrow,mul_le_mul_of_nonneg_left low pl.le]

theorem angle_of_width (unit : ‖N‖ = 1) (pr : 0 < r) (pl : 0 < l) (sl : l ≤ 1/4)
    (pd : 0 < δ) (sd : δ ≤ 1) (win : ‖i.residual X‖ = r)
    (outer : M*d ≤ 4*r*l ∧ 9*r*l/10 ≤ ‖i.residual X-r • N‖ ∧
      ‖i.residual X-r • N‖ ≤ 11*r*l/10)
    (large : 32*201 ≤ δ*M) (q : ‖i.foot X‖ ≤ 201*d) :
    Angle N X i l r δ := by
  have pos : 0 ≤ d := by linarith only [norm_nonneg (i.foot X),q]
  exact angle unit pr pl sl pd sd win outer.2.1 outer.2.2
    (by linarith only [mul_le_mul_of_nonneg_right large pos,
      mul_le_mul_of_nonneg_left outer.1 pd.le,q])

end Voronoi.Exponent.Grouping
