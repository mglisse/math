import Voronoi.Exponent.HeightOrder
import Voronoi.Exponent.LocalSecants

/-!
# Transversality on a tilted plane

In the comparable case of §8.4 a horizontal basis T,e is lifted to
a plane with vectors U,V. Its normal M is separated from the
orthogonal complement of the large residual N. Projecting V modulo
U yields a quantitative lower bound in the comparison direction.
-/

namespace Voronoi.Exponent.Height

open Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Scale E} {f : Frame E} {N X Y U V W M L R T e : E}
variable {a b c d t x ε δ K : ℝ}

/-- In this lemma f.N is the direction of the large residual, f.T
points along the projection of U off that residual, and f.e is
perpendicular to both. The fixed horizontal unit e detects V modulo U. -/
theorem plane_margin (f : Frame E) (basis : ‖e‖ = 1)
    (u : inner ℝ U e = 0) (v : inner ℝ V e = 1)
    (perp : inner ℝ U f.e = 0) (nonzero : inner ℝ U f.T ≠ 0)
    (nu : inner ℝ U M = 0) (nv : inner ℝ V M = 0) :
    |inner ℝ f.N M| ≤ 2*‖M‖*|inner ℝ V f.e| := by
  let k := inner ℝ V f.T / inner ℝ U f.T
  let W := V - k • U
  have ht : inner ℝ W f.T = 0 := by
    rw [show W = V-k • U from rfl,inner_sub_left,real_inner_smul_left]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ nonzero).symm
  have he : inner ℝ W f.e = inner ℝ V f.e := by
    simp [W,inner_sub_left,real_inner_smul_left,perp]
  have hw : 1 ≤ ‖W‖ := by
    simpa [W,inner_sub_left,real_inner_smul_left,u,v] using axis_bound basis W
  have hm : inner ℝ W M = 0 := by simp [W,inner_sub_left,real_inner_smul_left,nu,nv]
  have dot : inner ℝ W f.N * inner ℝ f.N M = -(inner ℝ V f.e * inner ℝ f.e M) := by
    have e := congrArg (fun z => inner ℝ z M) (f.split W)
    simp only [inner_add_left,real_inner_smul_left,hm,ht,he,zero_mul,add_zero] at e
    linarith only [e]
  have prod := congrArg abs dot
  rw [abs_mul,abs_neg,abs_mul] at prod
  have l := hw.trans (f.norm_bound W)
  rw [ht,abs_zero,add_zero,he] at l
  have n : |inner ℝ f.N M| ≤ ‖M‖ := by
    rw [real_inner_comm]; exact axis_bound f.normN _
  have g : |inner ℝ f.e M| ≤ ‖M‖ := by
    rw [real_inner_comm]; exact axis_bound f.norme _
  linarith only [prod,mul_le_mul_of_nonneg_right l (abs_nonneg (inner ℝ f.N M)),
    mul_le_mul_of_nonneg_left n (abs_nonneg (inner ℝ V f.e)),
    mul_le_mul_of_nonneg_left g (abs_nonneg (inner ℝ V f.e))]

theorem angle (dir : Transverse f U a b) (unit : ‖U‖ = 1)
    (normal : inner ℝ U M = 0) :
    |inner ℝ f.N M| ≤ 2*a*‖M‖ := by
  have g := norm_add_le (a • f.T) (b • f.N)
  rw [← dir.eq,unit,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos dir.pos,f.normT,f.normN,mul_one,mul_one] at g
  have p := normal
  rw [dir.eq,inner_add_left,real_inner_smul_left,real_inner_smul_left] at p
  have q := congrArg abs (eq_neg_of_add_eq_zero_right p)
  rw [abs_mul,abs_neg,abs_mul,abs_of_pos dir.pos] at q
  have n := axis_bound f.normN M
  have t := axis_bound f.normT M
  rw [real_inner_comm] at n t
  linarith only [q,mul_le_mul_of_nonneg_right g (abs_nonneg (inner ℝ f.N M)),
    mul_le_mul_of_nonneg_left t dir.pos.le,mul_le_mul_of_nonneg_left n dir.pos.le]

/-- Lift a horizontal direction to the plane of slope L. -/
noncomputable def lift (N L U : E) (d : ℝ) := U + (d*inner ℝ U L) • N

theorem lift_margin (orth : inner ℝ X M + d*inner ℝ X L * z N M = 0) :
    inner ℝ (lift N L X d) M = 0 := by
  rwa [lift,inner_add_left,real_inner_smul_left,← alt N M]

theorem chart_split (s : Scale E) (X : E) : s.chart X =
    s.D⁻¹ • h s.N X + z s.N X • s.N := by
  rw [Scale.chart,ContinuousLinearMap.smul_apply,Scale.P,s.axis_apply,horizontal,alt]
  have p := s.pos
  have u : s.D⁻¹ * s.D = 1 := inv_mul_cancel₀ p.ne'
  rw [smul_add,smul_sub,smul_smul,smul_smul,← mul_assoc,mul_sub,u,mul_one]
  module

theorem lift_secant (hor : h s.N X = x • e) (px : 0 ≤ x) (unit : ‖e‖ = 1)
    (slope : |z s.N X - inner ℝ (h s.N X) L| ≤ δ/s.D * ‖h s.N X‖) :
    ‖s.chart X - (x/s.D) • lift s.N L e s.D‖ ≤ δ*(x/s.D) := by
  have eq : s.chart X - (x/s.D) • lift s.N L e s.D =
      (z s.N X - inner ℝ (h s.N X) L) • s.N := by
    rw [chart_split,lift,hor,smul_smul,real_inner_smul_left,smul_add,smul_smul,
      ← mul_assoc,div_mul_cancel₀ _ s.pos.ne',div_eq_inv_mul]
    module
  rw [eq,norm_smul,Real.norm_eq_abs,s.unit,mul_one]
  rw [hor,norm_smul,Real.norm_eq_abs,abs_of_nonneg px,unit,mul_one] at slope
  rw [hor]
  exact slope.trans_eq (by ring)

theorem usable (axis : ‖e‖ = 1) (px : 0 ≤ x) (pe : 0 ≤ ε)
    (size : ‖V‖ ≤ K) (margin : ε*(K+δ)+δ ≤ inner ℝ e V)
    (close : ‖W-x • V‖ ≤ δ*x) : ε*‖W‖ ≤ inner ℝ e W := by
  have p := (axis_bound axis _).trans close
  rw [inner_sub_left,real_inner_smul_left,real_inner_comm] at p
  have n := norm_le_norm_sub_add W (x • V)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg px] at n
  have h : ‖W‖ ≤ x*(K+δ) := by linarith only [close,n,mul_le_mul_of_nonneg_left size px]
  rw [real_inner_comm e V] at p
  linarith only [mul_le_mul_of_nonneg_left h pe,mul_le_mul_of_nonneg_left margin px,
    (abs_le.mp p).1]

end Voronoi.Exponent.Height
