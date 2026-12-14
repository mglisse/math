import Voronoi.Exponent.Hessian

/-!
# The transverse lower bound in the second regime of (19)

A dual functional suffices to control the two components of a vector
in the normalized Hessian. The resulting inequalities avoid any
choice of eigenvectors in a near-degenerate problem.
-/

namespace Voronoi.Exponent.Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L V W T : E} {K : ℝ} {f : Frame E}

theorem axis_bound {u : E} (unit : ‖u‖ = 1) (X : E) : |inner ℝ X u| ≤ ‖X‖ := by
  simpa only [unit,mul_one] using abs_real_inner_le_norm X u

theorem third_component (f : Frame E) {X : E} (b : ‖L‖ ≤ 1) :
    |inner ℝ L X - inner ℝ X f.e * inner ℝ L f.e| ≤
      |inner ℝ X f.N| + |inner ℝ X f.T| := by
  have eq : inner ℝ L X = inner ℝ X f.N * inner ℝ L f.N +
      inner ℝ X f.T * inner ℝ L f.T + inner ℝ X f.e * inner ℝ L f.e := by
    conv_lhs => rw [f.split X]
    simp only [inner_add_right,real_inner_smul_right]
  rw [eq,add_sub_cancel_right]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) ((axis_bound f.normN L).trans b))
    (mul_le_of_le_one_right (abs_nonneg _) ((axis_bound f.normT L).trans b))

theorem dual_angle (d : Dual L V W) (f : Frame E) (unit : ‖W‖ = 1) :
    |inner ℝ L f.e| ≤ 2*(|inner ℝ W f.N|+|inner ℝ W f.T|) := by
  have a := third_component f (X:=W) d.bound
  rw [d.zero,zero_sub,abs_neg,abs_mul] at a
  have b := f.norm_bound W
  rw [unit] at b
  have c := (axis_bound f.norme L).trans d.bound
  linarith only [a,mul_le_mul_of_nonneg_right b (abs_nonneg (inner ℝ L f.e)),
    mul_le_mul_of_nonneg_left c
      (add_nonneg (abs_nonneg (inner ℝ W f.N)) (abs_nonneg (inner ℝ W f.T)))]

theorem dual_frame (d : Dual L V W) (f : Frame E) (unit : ‖W‖ = 1)
    (bound : ‖V‖ ≤ K) :
    1/2 ≤ |inner ℝ V f.N| + |inner ℝ V f.T| +
      2*K*(|inner ℝ W f.N| + |inner ℝ W f.T|) := by
  have a := third_component f (X:=V) d.bound
  have b := mul_le_mul ((axis_bound f.norme V).trans bound) (dual_angle d f unit)
    (abs_nonneg _) ((norm_nonneg _).trans bound)
  have c := le_abs_self (inner ℝ V f.e * inner ℝ L f.e)
  rw [abs_mul] at c
  linarith only [b,c,d.large,(abs_le.mp a).2]

theorem prod_components (d : Dual L V W) (unit : ‖W‖ = 1) (bound : ‖V‖ ≤ K) (T : E) :
    |inner ℝ W T| ≤ 2*‖prod V W T‖ ∧
    |inner ℝ V T| ≤ (1+2*K)*‖prod V W T‖ := by
  have a := (abs_real_inner_le_norm L (prod V W T)).trans
    (mul_le_of_le_one_left (norm_nonneg _) d.bound)
  have eq : inner ℝ L (prod V W T) = inner ℝ W T * inner ℝ L V := by
    rw [prod,inner_add_right,real_inner_smul_right,real_inner_smul_right,d.zero,mul_zero,
      add_zero]
  rw [eq,abs_mul] at a
  have c := d.large.trans (le_abs_self _)
  have k : |inner ℝ W T| ≤ 2*‖prod V W T‖ := by
    linarith only [a,mul_le_mul_of_nonneg_left c (abs_nonneg (inner ℝ W T))]
  refine ⟨k,?_⟩
  have b := norm_sub_le (prod V W T) (inner ℝ W T • V)
  have e : prod V W T - inner ℝ W T • V = inner ℝ V T • W := by
    rw [prod,add_sub_cancel_left]
  rw [e,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,unit,mul_one] at b
  linarith only [b,mul_le_mul k bound (norm_nonneg _) ((abs_nonneg _).trans k)]

/-- Express T by its normal and transverse components. -/
structure Transverse (f : Frame E) (T : E) (a b : ℝ) : Prop where
  eq : T = a • f.T + b • f.N
  pos : 0 < a
  small : a ≤ 1
  normal : |b| ≤ 1

variable {a b : ℝ}

theorem Transverse.coord (h : Transverse f T a b) (v : E) :
    a * |inner ℝ v f.T| ≤ |inner ℝ v T| + |inner ℝ v f.N| := by
  have e : a * inner ℝ v f.T = inner ℝ v T - b * inner ℝ v f.N := by
    rw [h.eq,inner_add_right,real_inner_smul_right,real_inner_smul_right,add_sub_cancel_right]
  rw [← abs_of_pos h.pos,← abs_mul,e]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) h.normal

/-- An explicit lower bound, uniform over the contraction scale.
The first two terms are small in the quadratic regime. -/
theorem transverse_bound (d : Dual L V W) (unit : ‖W‖ = 1) (bound : ‖V‖ ≤ K)
    (h : Transverse f T a b) :
    a/2 ≤ 2*|inner ℝ V f.N| + 4*K*|inner ℝ W f.N| + (1+6*K)*‖prod V W T‖ := by
  have hK := (norm_nonneg _).trans bound
  obtain ⟨first,second⟩ := prod_components d unit bound T
  have p := mul_le_mul_of_nonneg_left (dual_frame d f unit bound) h.pos.le
  have av := mul_le_mul_of_nonneg_right h.small (abs_nonneg (inner ℝ V f.N))
  have aw := mul_le_mul_of_nonneg_right h.small (abs_nonneg (inner ℝ W f.N))
  linarith only [p,second,av,h.coord V,mul_le_mul_of_nonneg_left first hK,
    mul_le_mul_of_nonneg_left aw hK,mul_le_mul_of_nonneg_left (h.coord W) hK]

end Voronoi.Exponent.Local
