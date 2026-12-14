import Voronoi.Exponent.Rescale
import Voronoi.Exponent.Frame

/-!
# Factoring the Hessian of a comparison

In the small-diameter chart two directions v,w have unit length
after contraction by P. With signs making P v and P w acute, set
V = (v+w)/2 and W = (v-w)/‖v-w‖. The normalized Hessian is the
symmetric product of V and W. The vector P²V annihilates W while
its product with V is at least 1/2, uniformly as D tends to zero.
-/

namespace Voronoi.Exponent.Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def axis (v z : E) := inner ℝ v z • v
noncomputable def hess (v w z : E) := axis v z - axis w z
noncomputable def avg (v w : E) := (1/2 : ℝ) • (v+w)
noncomputable def unitDiff (v w : E) := ‖v-w‖⁻¹ • (v-w)
noncomputable def prod (V W z : E) := inner ℝ W z • V + inner ℝ V z • W

theorem hess_factor {v w : E} (ne : v ≠ w) (z : E) :
    hess v w z = ‖v-w‖ • prod (avg v w) (unitDiff v w) z := by
  have p := (norm_pos_iff.mpr (sub_ne_zero.mpr ne)).ne'
  have sc (r : ℝ) (V W : E) : r • prod V W z = prod V (r • W) z := by
    simp only [prod,real_inner_smul_left,smul_add,smul_smul]
    module
  rw [sc,unitDiff,smul_smul,mul_inv_cancel₀ p,one_smul]
  simp only [hess,axis,prod,avg,real_inner_smul_left,inner_sub_left,inner_add_left]
  module

theorem hess_bilinear (v w z : E) :
    inner ℝ (hess v w z) z = (inner ℝ v z)^2 - (inner ℝ w z)^2 := by
  rw [hess,axis,axis,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  ring

theorem symmetric (v w a b : E) :
    inner ℝ (hess v w a) b = inner ℝ (hess v w b) a := by
  simp only [hess,axis,inner_sub_left,real_inner_smul_left]
  ring

theorem hess_add (v w x y : E) :
    hess v w (x+y) = hess v w x + hess v w y := by
  simp only [hess,axis,inner_add_right,add_smul]
  abel

theorem hess_smul (v w x : E) (t : ℝ) : hess v w (t • x) = t • hess v w x := by
  simp only [hess,axis,real_inner_smul_right,smul_sub,smul_smul]

variable {v w V W Z L T : E} {K : ℝ}

theorem hess_norm (hv : ‖v‖ ≤ K) (hw : ‖w‖ ≤ K) (z : E) :
    ‖hess v w z‖ ≤ 2*K*‖v-w‖*‖z‖ := by
  have eq : hess v w z = inner ℝ (v-w) z • v + inner ℝ w z • (v-w) := by
    simp only [hess,axis,inner_sub_left,sub_smul,smul_sub]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have a := mul_le_mul (abs_real_inner_le_norm (v-w) z) hv (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have b := (abs_real_inner_le_norm w z).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  linarith only [a,mul_le_mul_of_nonneg_right b (norm_nonneg (v-w))]

theorem unit_diff (ne : v ≠ w) : ‖unitDiff v w‖ = 1 := by
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  rw [unitDiff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']

theorem avg_norm (hv : ‖v‖ ≤ K) (hw : ‖w‖ ≤ K) : ‖avg v w‖ ≤ K := by
  rw [avg,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [hv,hw,norm_add_le v w]

/-- A uniformly bounded linear functional separating V and W. -/
structure Dual (L V W : E) : Prop where
  bound : ‖L‖ ≤ 1
  large : 1/2 ≤ inner ℝ L V
  zero : inner ℝ L W = 0

theorem dual (s : Scale E) (hv : ‖s.P v‖ = 1) (hw : ‖s.P w‖ = 1)
    (acute : 0 ≤ inner ℝ (s.P v) (s.P w)) :
    Dual (s.P (s.P (avg v w))) (avg v w) (unitDiff v w) := by
  have eq : s.P (avg v w) = avg (s.P v) (s.P w) := by
    rw [avg,map_smul,map_add,avg]
  refine ⟨(s.contract _).trans ?_,?_,?_⟩
  · rw [eq]
    exact avg_norm hv.le hw.le
  · rw [s.dotP,eq,real_inner_self_eq_norm_sq,avg,norm_smul,Real.norm_eq_abs,mul_pow,
      sq_abs,norm_add_sq_real,hv,hw]
    linarith
  · rw [s.dotP,eq,unitDiff,map_smul,map_sub,avg,real_inner_smul_left,real_inner_smul_right,
      inner_add_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,hv,hw,real_inner_comm (s.P v) (s.P w)]
    ring

/-- Choose the sign of the second site with no change to the Hessian
or to the absolute direction-residual comparison. -/
theorem signed (s : Scale E) (i j : Site E) :
    ∃ w : E, ‖w‖ = ‖s.v j‖ ∧ ‖s.P w‖ = 1 ∧ 0 ≤ inner ℝ (s.P (s.v i)) (s.P w) ∧
    (∀ z, axis w z = axis (s.v j) z) ∧ (∀ z, |inner ℝ w z| = |inner ℝ (s.v j) z|) := by
  rcases le_total 0 (inner ℝ (s.P (s.v i)) (s.P (s.v j))) with h|h
  · exact ⟨_,rfl,s.normPv _,h,fun _ => rfl,fun _ => rfl⟩
  · refine ⟨-s.v j,norm_neg _,?_,?_,?_,?_⟩
    · simp [j.unit]
    · rw [map_neg,inner_neg_right]; exact neg_nonneg.mpr h
    · intro z; simp [axis,inner_neg_left]
    · intro z; simp [inner_neg_left]

end Voronoi.Exponent.Local
