import Voronoi.General
import Voronoi.Lines

/-!
# Full rank gives affine independence of the nearest projections
-/

namespace Voronoi.Lines

open Exponent Exponent.Nearest Arbitrary Set
open scoped Classical RealInnerProductSpace
noncomputable section

variable {α β : Type} {L : α → Site R3} {S : Finset α} {x : R3}

def affine (s : Site R3) := AffineSubspace.mk' s.p (Submodule.span ℝ ({s.u} : Set R3))

theorem dimension (s : Site R3) : Module.finrank ℝ (affine s).direction = 1 := by
  rw [affine,AffineSubspace.direction_mk']
  apply finrank_span_singleton
  intro e
  have := s.unit
  simp [e] at this

theorem affine_range (s : Site R3) : Set.range s.atStation = (affine s : Set R3) := by
  ext p
  rw [SetLike.mem_coe,affine,AffineSubspace.mem_mk',Submodule.mem_span_singleton]
  change (∃ t : ℝ, s.p + t • s.u = p) ↔ ∃ t : ℝ, t • s.u = p-s.p
  exact exists_congr fun t => by rw [eq_sub_iff_add_eq,add_comm]

/-- The internal foot of a line is its Mathlib orthogonal projection. -/
theorem projection {i : AffineSubspace ℝ R3} [Nonempty i]
    {a : Site R3} (e : Set.range a.atStation = (i : Set R3)) (x : R3) :
    (EuclideanGeometry.orthogonalProjection i x : R3) = a.foot x := by
  let p := EuclideanGeometry.orthogonalProjection i x
  have m : (p : R3) ∈ Set.range a.atStation := by rw [e]; exact p.property
  obtain ⟨t,h⟩ := m
  have q : dist x (p : R3) = ‖a.residual x‖ :=
    (EuclideanGeometry.dist_orthogonalProjection_eq_infDist i x).trans (distance e x)
  rw [← h,dist_eq_norm] at q
  exact h.symm.trans (a.eq_closest x t (congrArg (fun r : ℝ => r^2) q))

/-- The linear test for all prescribed differences rules out an
affine dependence by testing its coefficients one at a time. -/
theorem independent (h : Regular L S x) {f : β → α} (inj : Function.Injective f)
    (wins : ∀ i, f i ∈ S) : AffineIndependent ℝ (fun i => (L (f i)).foot x) := by
  rw [affineIndependent_iff]
  intro A w s z i m
  obtain ⟨v,q⟩ := h (fun k => if k = f i then 1 else 0)
  have e (k) : inner ℝ ((L (f k)).foot x) v =
      (if k = i then 1 else (0:ℝ)) + (inner ℝ ((L (f i)).foot x) v - 1) := by
    have d := q (f k) (wins k) (f i) (wins i)
    simp only [inner_sub_left,inj.eq_iff,ite_true] at d
    linarith only [d]
  have u := congrArg (fun a : R3 => inner ℝ a v) z
  simp only [sum_inner,real_inner_smul_left,inner_zero_left] at u
  have v₀ := Finset.sum_congr (s₁:=A) rfl fun k _ => congrArg (fun r : ℝ => w k * r) (e k)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,s,zero_mul,add_zero,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',if_pos m] at v₀
  exact v₀.symm.trans u

theorem nonparallel {a b : Site R3} (h : -1 < inner ℝ a.u b.u ∧ inner ℝ a.u b.u < 1) :
    ¬ (affine a).Parallel (affine b) := by
  intro e
  have q := e.direction_eq
  rw [affine,affine,AffineSubspace.direction_mk',AffineSubspace.direction_mk'] at q
  have m : a.u ∈ Submodule.span ℝ ({b.u} : Set R3) := by
    rw [← q]
    exact Submodule.subset_span (by simp)
  obtain ⟨t,v⟩ := Submodule.mem_span_singleton.mp m
  have n := a.unit
  rw [← v,norm_smul,b.unit,mul_one,Real.norm_eq_abs] at n
  have k := abs_lt.mpr h
  rw [← v,real_inner_smul_left,Site.direction_sq,mul_one,n] at k
  exact k.false

end
end Voronoi.Lines
