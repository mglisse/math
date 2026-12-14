import Voronoi.Germ.Maximal

/-!
# A scalar order for points on a circle via inverse chords
-/

namespace Voronoi.Germ

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology ContDiff
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

/-- Inverting all chords through one foot puts the other feet on
the intersection of two planes. -/
def invPoint (z : R3) := (‖z‖^2)⁻¹ • z

theorem inv_norm (g : z ≠ 0) : ‖invPoint z‖^2 = (‖z‖^2)⁻¹ := by
  have p := sq_pos_of_pos (norm_pos_iff.mpr g)
  rw [invPoint,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),mul_pow,sq,
    mul_assoc,inv_mul_cancel₀ p.ne',mul_one]

theorem inv_twice (g : z ≠ 0) : invPoint (invPoint z) = z := by
  rw [invPoint,inv_norm g,inv_inv,invPoint,smul_inv_smul₀ (sq_pos_of_pos (norm_pos_iff.mpr g)).ne']

theorem inv_eq (h : x ∈ ties L T) (mi : i ∈ T) (mj : j ∈ T)
    (g : (L i).foot x ≠ (L j).foot x) :
    inner ℝ ((L j).residual x) (invPoint ((L i).foot x - (L j).foot x)) = 1/2 := by
  have p := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr g))
  have a := (L j).tie_dot (L i) x (h j mj i mi)
  rw [norm_sub_rev,← neg_sub ((L i).foot x) ((L j).foot x),inner_neg_left] at a
  rw [invPoint,real_inner_smul_right,real_inner_comm,← div_eq_inv_mul,div_eq_iff p.ne']
  linarith only [a]

/-- Every solution of the two plane equations can be written uniquely
as a point on one affine line. -/
theorem affine_line (ne : e ≠ 0) (a : inner ℝ e x = 0) (b : inner ℝ v x = 1/2) :
    ∃ p u : R3, u ≠ 0 ∧ inner ℝ u p = 0 ∧
      ∀ y, inner ℝ e y = 0 → inner ℝ v y = 1/2 →
        y = p + (inner ℝ u y / inner ℝ u u) • u := by
  obtain ⟨u,n,g,h⟩ := common_normal e v
  let p := x - (inner ℝ u x / inner ℝ u u) • u
  have t : inner ℝ u p = 0 := by
    unfold p
    rw [inner_sub_right,real_inner_smul_right,
      div_mul_cancel₀ _ (Fan.self_ne n),sub_self]
  have s : inner ℝ e p = 0 := by simp [p,inner_sub_right,real_inner_smul_right,a,g]
  have l : inner ℝ v p = 1/2 := by simp [p,inner_sub_right,real_inner_smul_right,b,h]
  let A := (innerSL ℝ e).prod ((innerSL ℝ v).prod (innerSL ℝ u))
  have onto : Function.Surjective A.toLinearMap := by
    rintro ⟨i,j,k⟩
    let r := i / inner ℝ e e
    refine ⟨r • e + (2*(j-r*inner ℝ v e)) • p + (k/inner ℝ u u) • u,?_⟩
    have d : inner ℝ u e = 0 := by rw [real_inner_comm,g]
    simp only [A,ContinuousLinearMap.coe_coe,ContinuousLinearMap.prod_apply,innerSL_apply_apply,
      inner_add_right,real_inner_smul_right,r,s,t,d,g,h,l,div_mul_cancel₀ _ (Fan.self_ne ne),
      div_mul_cancel₀ _ (Fan.self_ne n),mul_zero,add_zero,zero_add]
    ring_nf
  have rank : Module.finrank ℝ R3 = Module.finrank ℝ Z := by simp [Z,Module.finrank_prod]
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mpr onto
  refine ⟨p,u,n,t,fun y c f => inj ?_⟩
  simp only [A,ContinuousLinearMap.coe_coe,ContinuousLinearMap.prod_apply,innerSL_apply_apply,
    inner_add_right,real_inner_smul_right,s,t,g,h,l,c,f,div_mul_cancel₀ _ (Fan.self_ne n),
    mul_zero,add_zero,zero_add]

end
end Voronoi.Germ
