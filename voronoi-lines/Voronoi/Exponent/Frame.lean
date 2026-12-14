import Voronoi.Exponent.Geometry

/-! # Euclidean frames and narrow cones -/

namespace Voronoi.Exponent

/-- An orthonormal frame. The first coordinate measures height. -/
structure Frame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  N : E
  T : E
  e : E
  normN : ‖N‖ = 1
  normT : ‖T‖ = 1
  norme : ‖e‖ = 1
  NT : inner ℝ N T = 0
  Ne : inner ℝ N e = 0
  Te : inner ℝ T e = 0
  split : ∀ X : E, X = (inner ℝ X N) • N + (inner ℝ X T) • T + (inner ℝ X e) • e

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Frame

variable (f : Frame E)

@[simp] theorem NN : inner ℝ f.N f.N = 1 := by rw [real_inner_self_eq_norm_sq,f.normN,one_pow]
@[simp] theorem TT : inner ℝ f.T f.T = 1 := by rw [real_inner_self_eq_norm_sq,f.normT,one_pow]
@[simp] theorem ee : inner ℝ f.e f.e = 1 := by rw [real_inner_self_eq_norm_sq,f.norme,one_pow]
@[simp] theorem TN : inner ℝ f.T f.N = 0 := by rw [real_inner_comm,f.NT]
@[simp] theorem eN : inner ℝ f.e f.N = 0 := by rw [real_inner_comm,f.Ne]
@[simp] theorem eT : inner ℝ f.e f.T = 0 := by rw [real_inner_comm,f.Te]

noncomputable def V (t x : ℝ) : E := f.N + t • f.T + x • f.e

theorem dotV (u : E) (t x : ℝ) :
    inner ℝ u (f.V t x) = inner ℝ u f.N + t * inner ℝ u f.T + x * inner ℝ u f.e := by
  simp [V,inner_add_right,real_inner_smul_right]

@[simp] theorem VN (t x : ℝ) : inner ℝ (f.V t x) f.N = 1 := by
  simp [V,inner_add_left,real_inner_smul_left,f.normN]

@[simp] theorem VT (t x : ℝ) : inner ℝ (f.V t x) f.T = t := by
  simp [V,inner_add_left,real_inner_smul_left,f.normT,f.NT]

@[simp] theorem Ve (t x : ℝ) : inner ℝ (f.V t x) f.e = x := by
  simp [V,inner_add_left,real_inner_smul_left,f.norme,f.Ne,f.Te]

theorem coordinates {X : E} {r : ℝ} (h : inner ℝ X f.N = r) (pos : 0 < r) :
    X = r • f.V (inner ℝ X f.T / r) (inner ℝ X f.e / r) := by
  rw [V,smul_add,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ pos.ne',
    mul_div_cancel₀ _ pos.ne',← h]
  exact f.split X

theorem norm_bound (u : E) :
    ‖u‖ ≤ |inner ℝ u f.N| + |inner ℝ u f.T| + |inner ℝ u f.e| := by
  conv_lhs => rw [f.split u]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp [norm_smul,f.normN,f.normT,f.norme]

/-- The polar slope of the projection of a vector to the NT-plane. -/
noncomputable def slope (X : E) : ℝ := inner ℝ X f.T / inner ℝ X f.N

/-- The projected slope determines the whole direction in a plane
whose normal has a nonzero e-component. -/
theorem proportional {u X Y : E} (transv : inner ℝ u f.e ≠ 0)
    (perpX : inner ℝ u X = 0) (perpY : inner ℝ u Y = 0)
    (posX : 0 < inner ℝ X f.N) (posY : 0 < inner ℝ Y f.N)
    (eq : f.slope X = f.slope Y) :
    Y = (inner ℝ Y f.N / inner ℝ X f.N) • X := by
  let k := inner ℝ Y f.N / inner ℝ X f.N
  let D := Y - k • X
  have hn : inner ℝ D f.N = 0 := by
    unfold D k
    rw [inner_sub_left,real_inner_smul_left,div_mul_cancel₀ _ posX.ne',sub_self]
  have ht : inner ℝ D f.T = 0 := by
    unfold D k
    unfold slope at eq
    rw [inner_sub_left,real_inner_smul_left]
    field_simp
    linarith [(div_eq_div_iff posX.ne' posY.ne').mp eq]
  have hD : D = (inner ℝ D f.e) • f.e := by
    simpa only [hn,ht,zero_smul,zero_add] using f.split D
  have hu : inner ℝ u D = 0 := by
    unfold D
    rw [inner_sub_right,real_inner_smul_right,perpX,perpY,mul_zero,sub_zero]
  rw [hD,real_inner_smul_right] at hu
  rw [(mul_eq_zero.mp hu).resolve_right transv,zero_smul] at hD
  exact sub_eq_zero.mp hD

end Frame

/-- The assumptions are homogeneous in the two positive scales. -/
theorem acute_cones {e U W : E} (unit : ‖e‖ = 1) {r s : ℝ}
    (pr : 0 < r) (ps : 0 < s) (hU : ‖U - r • e‖ ≤ r/4)
    (hW : ‖W - s • e‖ ≤ s/4) : 0 < inner ℝ U W := by
  have Uw : ‖U‖ ≤ r*5/4 := by
    have hu := norm_le_norm_sub_add U (r • e)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pr,unit] at hu
    linarith
  have h := (abs_real_inner_le_norm (U-r • e) e).trans
    (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit] at h
  have hu : r*3/4 ≤ inner ℝ U e := by linarith [(abs_le.mp h).1]
  have g := (abs_real_inner_le_norm U (W-s • e)).trans
    (mul_le_mul Uw hW (norm_nonneg _) (by positivity))
  rw [inner_sub_right,real_inner_smul_right] at g
  linarith only [(abs_le.mp g).1,mul_le_mul_of_nonneg_left hu ps.le,mul_pos pr ps]

end Voronoi.Exponent
