import Voronoi.Exponent.Oblique
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Choosing orthonormal frames in dimension three

A pair of reflections prescribes the first two axes. The sign of
the third can be chosen independently. The final estimate gives a
uniform condition number in the separated test.
-/

namespace Voronoi.Exponent.Frame

open Submodule Local
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N T U V W M : E}

noncomputable def ofBasis (b : OrthonormalBasis (Fin 3) ℝ E) : Frame E where
  N := b 0
  T := b 1
  e := b 2
  normN := b.orthonormal.1 _
  normT := b.orthonormal.1 _
  norme := b.orthonormal.1 _
  NT := b.orthonormal.inner_eq_zero (by decide)
  Ne := b.orthonormal.inner_eq_zero (by decide)
  Te := b.orthonormal.inner_eq_zero (by decide)
  split x := by
    have e := (b.sum_repr x).symm
    simp only [Fin.sum_univ_three,OrthonormalBasis.repr_apply_apply,real_inner_comm x] at e
    exact e

noncomputable def euclidean : Frame (EuclideanSpace ℝ (Fin 3)) :=
  ofBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

noncomputable def map (f : Frame E) (R : E ≃ₗᵢ[ℝ] E) : Frame E where
  N := R f.N
  T := R f.T
  e := R f.e
  normN := (R.norm_map _).trans f.normN
  normT := (R.norm_map _).trans f.normT
  norme := (R.norm_map _).trans f.norme
  NT := (R.inner_map_map _ _).trans f.NT
  Ne := (R.inner_map_map _ _).trans f.Ne
  Te := (R.inner_map_map _ _).trans f.Te
  split x := by
    obtain ⟨y,rfl⟩ := R.surjective x
    simpa only [map_add,map_smul,R.inner_map_map] using congrArg R (f.split y)

noncomputable def flip (f : Frame E) : Frame E where
  N := f.N
  T := f.T
  e := -f.e
  normN := f.normN
  normT := f.normT
  norme := (norm_neg _).trans f.norme
  NT := f.NT
  Ne := by simp [f.Ne]
  Te := by simp [f.Te]
  split x := by simpa only [inner_neg_right,neg_smul,smul_neg,neg_neg] using f.split x

theorem with_axes (f : Frame E) (n : ‖N‖ = 1) (t : ‖T‖ = 1)
    (perp : inner ℝ N T = 0) (V : E) :
    ∃ g : Frame E, g.N = N ∧ g.T = T ∧ 0 ≤ inner ℝ g.e V := by
  let R := (ℝ ∙ (f.N-N))ᗮ.reflection
  let k := f.map R
  have hn : k.N = N := reflection_sub (f.normN.trans n.symm)
  let S := (ℝ ∙ (k.T-T))ᗮ.reflection
  let g := k.map S
  have gn : g.N = N := by
    change S k.N = N
    rw [hn]
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left,inner_sub_right,perp,← hn,k.NT,sub_zero]
  have gt : g.T = T := reflection_sub (k.normT.trans t.symm)
  rcases le_total 0 (inner ℝ g.e V) with a|a
  · exact ⟨g,gn,gt,a⟩
  · exact ⟨g.flip,gn,gt,by change 0 ≤ inner ℝ (-g.e) V; rwa [inner_neg_left,neg_nonneg]⟩

noncomputable def direction (U : E) := ‖U‖⁻¹ • U

theorem dir_unit (p : 0 < ‖U‖) : ‖direction U‖ = 1 := by
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']

theorem dir_eq (p : 0 < ‖U‖) : U = ‖U‖ • direction U := by
  rw [direction,smul_smul,mul_inv_cancel₀ p.ne',one_smul]

theorem separated_axes (seed : Frame E) (n : ‖N‖ = 1) (t : ‖T‖ = 1)
    (perp : inner ℝ T M = 0) (margin : 0 < |inner ℝ N M|) (V : E) :
    ∃ (g : Frame E) (a b : ℝ), g.N = N ∧ 0 ≤ inner ℝ g.e V ∧
      Transverse g T a b ∧ |inner ℝ N M| ≤ 2*a*‖M‖ := by
  let b := inner ℝ N T
  let U := T-b • N
  have p : 0 < ‖U‖ := by
    apply norm_pos_iff.mpr
    intro ez
    have eq : T = b • N := sub_eq_zero.mp ez
    have size : |b| = 1 := by
      have e := t
      rw [eq,norm_smul,Real.norm_eq_abs,n,mul_one] at e
      exact e
    rw [eq,real_inner_smul_left] at perp
    have pos := mul_pos (show 0 < |b| from size.symm ▸ zero_lt_one) margin
    rw [← abs_mul,perp,abs_zero] at pos
    exact lt_irrefl _ pos
  have orth : inner ℝ N (direction U) = 0 := by
    rw [direction,real_inner_smul_right]
    change _ * inner ℝ N (T-b • N) = _
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,n,one_pow,
      mul_one,show inner ℝ N T = b from rfl,sub_self,mul_zero]
  obtain ⟨g,gn,gt,ge⟩ := seed.with_axes n (dir_unit p) orth V
  have small : ‖U‖ ≤ 1 := by
    have h := Height.h_bound n T
    exact h.trans_eq t
  have d : Transverse g T ‖U‖ b := by
    refine ⟨?_,p,small,by simpa only [b,real_inner_comm T N,t] using axis_bound n T⟩
    rw [gt,gn,← dir_eq p]
    exact (sub_add_cancel _ _).symm
  exact ⟨g,‖U‖,b,gn,ge,d,gn ▸ Height.angle d t perp⟩

end Voronoi.Exponent.Frame
