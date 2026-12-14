import Voronoi.Exponent.ParabolicArc

/-!
# Exact margins at the parabolic arc

All identities are algebraic in a real inner product space. The
difference of the squared stations gives both a nonzero horizontal
chord and a lower bound for each of the two residual projections.
-/

namespace Voronoi.Exponent.Mixed

open Height Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N v e a b : E} {G p q c : ℝ}

noncomputable def planar (e v : E) := inner ℝ e v • e
noncomputable def gradient (N v e : E) (p : ℝ) := planar e v + p • N
noncomputable def residual (N v e : E) (G : ℝ) := v - planar e v + G • N
noncomputable def chord (N v a b : E) (p q : ℝ) :=
  gradient N v a p - gradient N v b q

theorem station_sq (e v : E) : inner ℝ (planar e v) v = (inner ℝ e v)^2 := by
  rw [planar,real_inner_smul_left,pow_two]

theorem foot_sq (ue : ‖e‖ = 1) (v : E) :
    inner ℝ (planar e v) (planar e v) = (inner ℝ e v)^2 := by
  rw [planar,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,ue,one_pow,mul_one,pow_two]

theorem chord_size (uv : ‖v‖ = 1) (a b : E) :
    (inner ℝ b v)^2-(inner ℝ a v)^2 ≤ ‖planar a v-planar b v‖ := by
  have l := axis_bound uv (planar a v-planar b v)
  rw [inner_sub_left,station_sq,station_sq] at l
  linarith only [(abs_le.mp l).1]

theorem lower_alt (unit : ‖N‖ = 1) (vert : z N e = 0) (flat : z N v = 0) (G : ℝ) :
    |G| ≤ ‖residual N v e G‖ := by
  have l := z_bound unit (residual N v e G)
  have p : z N N = 1 := by rw [alt,real_inner_self_eq_norm_sq,unit,one_pow]
  simpa only [residual,planar,map_add,map_sub,map_smul,vert,flat,p,
    smul_eq_mul,mul_zero,mul_one,sub_zero,zero_add] using l

theorem speed_lower (uv : ‖v‖ = 1) (flat : z N v = 0) (G : ℝ) :
    1 ≤ ‖tangent N v G‖ := by
  have e := axis_bound uv (tangent N v G)
  rw [tangent,inner_add_left,real_inner_smul_left,← alt N v,flat,mul_zero,add_zero,
    real_inner_self_eq_norm_sq,uv,one_pow,abs_one] at e
  exact e

theorem plane_identities (un : ‖N‖ = 1) (ua : ‖a‖ = 1) (ub : ‖b‖ = 1)
    (fv : z N v = 0) (fa : z N a = 0) (fb : z N b = 0)
    (eq : 2*(p-q)*G = (inner ℝ b v)^2-(inner ℝ a v)^2) :
    inner ℝ (chord N v a b p q) (tangent N v G) = 0 ∧
    inner ℝ (chord N v a b p q) (residual N v a G) = -‖planar a v-planar b v‖^2/2 ∧
    inner ℝ (chord N v a b p q) (residual N v b G) = ‖planar a v-planar b v‖^2/2 := by
  have a₀ : inner ℝ N (planar a v) = 0 := by rw [planar,real_inner_smul_right,← alt N a,fa,mul_zero]
  have b₀ : inner ℝ N (planar b v) = 0 := by rw [planar,real_inner_smul_right,← alt N b,fb,mul_zero]
  have a₁ : inner ℝ (planar a v) N = 0 := by rw [real_inner_comm,a₀]
  have b₁ : inner ℝ (planar b v) N = 0 := by rw [real_inner_comm,b₀]
  have nn : inner ℝ N N = 1 := by rw [real_inner_self_eq_norm_sq,un,one_pow]
  have diff : ‖planar a v-planar b v‖^2 =
      (inner ℝ a v)^2+(inner ℝ b v)^2-2*inner ℝ (planar a v) (planar b v) := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
      foot_sq ua,foot_sq ub,real_inner_comm (planar a v) (planar b v)]
    ring
  have d : inner ℝ N v = 0 := fv
  have ab := real_inner_comm (planar a v) (planar b v)
  simp only [chord,gradient,tangent,residual,inner_sub_left,inner_add_left,inner_sub_right,
    inner_add_right,real_inner_smul_left,real_inner_smul_right,station_sq,foot_sq ua,foot_sq ub,
    a₀,b₀,a₁,b₁,nn,d,diff,ab,mul_zero,zero_add,add_zero,mul_one]
  constructor
  · linarith only [eq]
  constructor <;> linarith only [eq]

theorem margins (un : ‖N‖ = 1) (uv : ‖v‖ = 1) (ua : ‖a‖ = 1) (ub : ‖b‖ = 1)
    (fv : z N v = 0) (fa : z N a = 0) (fb : z N b = 0)
    (eq : 2*(p-q)*G = (inner ℝ b v)^2-(inner ℝ a v)^2)
    (sep : c^2 ≤ (inner ℝ b v)^2-(inner ℝ a v)^2) :
    inner ℝ (chord N v a b p q) (tangent N v G) = 0 ∧
    c^4/2 ≤ |inner ℝ (chord N v a b p q) (residual N v a G)| ∧
    c^4/2 ≤ |inner ℝ (chord N v a b p q) (residual N v b G)| := by
  obtain ⟨mid,left,right⟩ := plane_identities un ua ub fv fa fb eq
  have d := sq_le_sq₀ (sq_nonneg c) (norm_nonneg (planar a v-planar b v))
  have g := d.mpr (sep.trans (chord_size uv a b))
  rw [left,right]
  exact ⟨mid,by linarith only [g,neg_le_abs (-‖planar a v-planar b v‖^2/2)],
    by linarith only [g,le_abs_self (‖planar a v-planar b v‖^2/2)]⟩

end Voronoi.Exponent.Mixed
