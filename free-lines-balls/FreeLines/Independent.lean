import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Data.Finsupp.Encodable
import FreeLines.Geometry

/-!
# Generic real parameters

Every open box contains an algebraically independent tuple over the rationals.
Such a tuple admits arbitrary first-order variations preserving all rational
polynomial identities, including identities that involve auxiliary real numbers.

The second assertion follows by extending to a transcendence basis, then lifting
the identity map on the reals to the dual numbers. There is no continuity
assumption on this *algebraic* lift.
-/

open Function TrivSqZeroExt MvPolynomial
noncomputable section
namespace FreeLines

variable {ι : Type*}

private theorem dense_nonzero [Fintype ι] {p : MvPolynomial ι ℝ} (hp : p ≠ 0) :
    Dense {x | MvPolynomial.eval x p ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨x,hx⟩
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hx)
  by_contra hn
  apply hp
  apply MvPolynomial.funext_set (fun i => Set.Ioo (x i - r) (x i + r))
    (fun i => Set.Ioo_infinite (by linarith))
  intro y hy
  rw [map_zero]
  by_contra he
  refine hn ⟨y,h ?_,he⟩
  apply (dist_pi_lt_iff hr).mpr
  intro i
  have hh : x i - r < y i ∧ y i < x i + r := hy i (Set.mem_univ _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem independent_dense [Fintype ι] :
    Dense {x : ι → ℝ | AlgebraicIndependent ℚ x} := by
  letI : Countable (MvPolynomial ι ℚ) := by
    change Countable ((ι →₀ ℕ) →₀ ℚ)
    infer_instance
  let lift := MvPolynomial.map (σ := ι) (algebraMap ℚ ℝ)
  let A (p : {p : MvPolynomial ι ℚ // p ≠ 0}) := {x | MvPolynomial.eval x (lift p.1) ≠ 0}
  have ho : ∀ p, IsOpen (A p) :=
    fun p => isOpen_ne_fun (continuous_eval _) continuous_const
  have hd : ∀ p, Dense (A p) := by
    intro p
    apply dense_nonzero
    intro h
    apply p.2
    exact MvPolynomial.map_injective _ (algebraMap ℚ ℝ).injective
      (h.trans (map_zero lift).symm)
  apply (dense_iInter_of_isOpen ho hd).mono
  intro x hx
  apply algebraicIndependent_iff.mpr
  intro p h
  by_contra hp
  have ne : MvPolynomial.eval x (lift p) ≠ 0 := Set.mem_iInter.mp hx ⟨p,hp⟩
  rw [show lift = MvPolynomial.map (σ := ι) (algebraMap ℚ ℝ) from rfl, eval_map] at ne
  exact ne h

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem smooth_basis {b : ι → ℝ} (hb : IsTranscendenceBasis ℚ b) :
    Algebra.FormallySmooth (Algebra.adjoin ℚ (Set.range b)) ℝ := by
  let K := IntermediateField.adjoin ℚ (Set.range b)
  have : Algebra.IsAlgebraic K ℝ := hb.isAlgebraic_field
  have : Algebra.FormallyEtale K ℝ := .of_isSeparable _ _
  have : Algebra.FormallySmooth (Algebra.adjoin ℚ (Set.range b)) K :=
    .of_isLocalization (nonZeroDivisors _)
  exact .comp _ K _

private theorem lift_first_order {R : Type*} [CommRing R] [Algebra R ℝ]
    [Algebra.FormallySmooth R ℝ] (f : R →+* DualNumber ℝ)
    (hf : ∀ r, (f r).fst = algebraMap R ℝ r) :
    ∃ d : ℝ →+* DualNumber ℝ, (∀ x, (d x).fst = x) ∧ ∀ r, d (algebraMap R ℝ r) = f r := by
  letI : Algebra R (DualNumber ℝ) := f.toAlgebra
  let g : DualNumber ℝ →ₐ[R] ℝ :=
    { (fstHom ℚ ℝ ℝ).toRingHom with commutes' := hf }
  have sur : Surjective g := fun x => ⟨inl x,rfl⟩
  have nil : IsNilpotent (RingHom.ker g.toRingHom) := by
    refine ⟨2, ?_⟩
    change (RingHom.ker g.toRingHom : Ideal (DualNumber ℝ)) ^ (2 : ℕ) = ⊥
    refine (pow_two (RingHom.ker g.toRingHom)).trans ?_
    apply bot_unique
    apply Ideal.mul_le.mpr
    intro x hx y hy
    change x.fst = 0 at hx
    change y.fst = 0 at hy
    rw [Ideal.mem_bot]
    exact TrivSqZeroExt.ext (by rw [fst_mul, hx, zero_mul, fst_zero])
      (by rw [DualNumber.snd_mul, hx, hy, zero_mul, mul_zero, add_zero, snd_zero])
  let D := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R ℝ) g sur nil
  exact ⟨D.toRingHom, fun x => Algebra.FormallySmooth.liftOfSurjective_apply
    (AlgHom.id R ℝ) g sur nil x, D.commutes⟩

private theorem basis_variation {b : ι → ℝ} (hb : IsTranscendenceBasis ℚ b)
    (v : ι → ℝ) :
    ∃ d : ℝ →+* DualNumber ℝ, (∀ x, (d x).fst = x) ∧ ∀ i, (d (b i)).snd = v i := by
  let y (i : ι) : DualNumber ℝ := ⟨b i, v i⟩
  let f := (aeval y).comp hb.1.repr
  have hf (r) : (f r).fst = algebraMap _ ℝ r := by
    change ((fstHom ℚ ℝ ℝ).comp (aeval y)) (hb.1.repr r) = _
    rw [comp_aeval]
    exact hb.1.aeval_repr r
  have := smooth_basis hb
  obtain ⟨d,h,g⟩ := lift_first_order f.toRingHom hf
  refine ⟨d,h,fun i => ?_⟩
  have e := g (hb.1.aevalEquiv (X i))
  rw [hb.1.algebraMap_aevalEquiv, aeval_X] at e
  rw [e]
  change ((aeval y : MvPolynomial ι ℚ →ₐ[ℚ] _) (hb.1.aevalEquiv.symm (hb.1.aevalEquiv (X i)))).snd = _
  rw [AlgEquiv.symm_apply_apply, aeval_X]
  rfl

/-- Extend infinitesimal motions of independent real numbers to all of ℝ. -/
theorem independent_variation {x : ι → ℝ} (h : AlgebraicIndependent ℚ x) (v : ι → ℝ) :
    ∃ d : ℝ →+* DualNumber ℝ, (∀ t, (d t).fst = t) ∧ ∀ i, (d (x i)).snd = v i := by
  obtain ⟨s,hsub,hb⟩ := exists_isTranscendenceBasis_superset (R := ℚ)
    (s := Set.range x) h.coe_range
  let a (i : ι) : s := ⟨x i, hsub (Set.mem_range_self i)⟩
  have hi : Injective a := fun _ _ he => h.injective (congrArg Subtype.val he)
  obtain ⟨d,hd,hv⟩ := basis_variation hb (extend a v 0)
  exact ⟨d,hd,fun i => (hv (a i)).trans (hi.extend_apply v 0 i)⟩

end FreeLines
