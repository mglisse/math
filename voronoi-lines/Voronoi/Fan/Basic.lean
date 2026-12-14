import Voronoi.Levels.Contact

/-!
# Coordinates at an exposed edge of the feet
-/

namespace Voronoi.Fan

open Finset Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

/-- The feet at indices `j,k` form a strictly exposed edge. -/
structure Edge (L : α → Site R3) (T : Finset α) (x : R3) (j k : α) (v : R3) : Prop where
  left : j ∈ T
  right : k ∈ T
  diff : (L k).foot x ≠ (L j).foot x
  nonzero : v ≠ 0
  tangent : inner ℝ ((L k).foot x - (L j).foot x) v = 0
  exposes : ∀ i ∈ T, i ≠ j → i ≠ k → inner ℝ ((L i).foot x - (L j).foot x) v < 0

/-- Slicing the bisector by height leaves just the exposing direction
in the tangent space. -/
structure Slice (g v e : R3) : Prop where
  zero : inner ℝ e v = 0
  line : ∀ w : R3, inner ℝ g w = 0 → inner ℝ e w = 0 → ∃ r : ℝ, w = r • v

theorem self_ne (h : x ≠ 0) : inner ℝ x x ≠ 0 := by
  rw [real_inner_self_eq_norm_sq]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h)

theorem slice_exists (nx : x ≠ 0) (nv : v ≠ 0) (d : inner ℝ x v = 0) :
    ∃ e, Slice x v e := by
  obtain ⟨e,ne,c,b⟩ := common_normal x v
  have b' : inner ℝ e v = 0 := by rw [real_inner_comm,b]
  refine ⟨e,b',?_⟩
  let A := (innerSL ℝ x).prod ((innerSL ℝ v).prod (innerSL ℝ e))
  have onto : Function.Surjective A.toLinearMap := by
    rintro ⟨l,m,r⟩
    refine ⟨(l / inner ℝ x x) • x + (m / inner ℝ v v) • v + (r / inner ℝ e e) • e,?_⟩
    have d' : inner ℝ v x = 0 := by rw [real_inner_comm,d]
    have c' : inner ℝ e x = 0 := by rw [real_inner_comm,c]
    simp only [A,ContinuousLinearMap.coe_coe,ContinuousLinearMap.prod_apply,innerSL_apply_apply,
      inner_add_right,real_inner_smul_right,d,d',c,c',b,b',div_mul_cancel₀ _ (self_ne nx),
      div_mul_cancel₀ _ (self_ne nv),div_mul_cancel₀ _ (self_ne ne),mul_zero,add_zero,zero_add]
  have rank : Module.finrank ℝ R3 = Module.finrank ℝ Z := by
    simp [Module.finrank_prod,Z]
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mpr onto
  intro w a f
  refine ⟨inner ℝ v w / inner ℝ v v,inj ?_⟩
  simp only [A,ContinuousLinearMap.coe_coe,ContinuousLinearMap.prod_apply,innerSL_apply_apply,
    real_inner_smul_right,d,a,b',f,div_mul_cancel₀ _ (self_ne nv),mul_zero]

theorem Edge.slice (h : Edge L T x j k v) :
    ∃ e, Slice ((L k).foot x - (L j).foot x) v e :=
  slice_exists (sub_ne_zero.mpr h.diff) h.nonzero h.tangent

def arrange (jk : k ≠ j) (ij : i ≠ j) (ik : i ≠ k) : Order3 {j,k,i} :=
  ⟨j,k,i,jk.symm,ij.symm,ik.symm,rfl⟩

theorem Edge.ne (h : Edge L T x j k v) : k ≠ j := by
  rintro rfl
  exact h.diff rfl

theorem Edge.regular (h : Edge L T x j k v)
    (sl : Slice ((L k).foot x - (L j).foot x) v e)
    (m : i ∈ T) (ij : i ≠ j) (ik : i ≠ k) :
    (arrange h.ne ij ik).Independent L x e := by
  intro p l f g
  obtain ⟨a,rfl⟩ := sl.line p l g
  change inner ℝ ((L i).foot x - (L j).foot x) (a • v) = 0 at f
  rw [real_inner_smul_right] at f
  rw [(mul_eq_zero.mp f).resolve_right (h.exposes i m ij ik).ne,zero_smul]

end
end Voronoi.Fan
