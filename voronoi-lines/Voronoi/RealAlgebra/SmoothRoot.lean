import Voronoi.RealAlgebra.Line
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth motion of a selected algebraic sample
-/

namespace Voronoi.RealAlgebra

open Polynomial Finset Filter Set
open scoped Classical Topology

variable {R : Type*} [CommRing R] {p q : R[X]} {s t : Finset R[X]}
variable {σ τ : R →+* ℝ} {a b c d x y z u v : ℝ} {n m : ℕ}

/-- Strict differentiability at a single point. -/
def Smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (x : ℝ) :=
  ∃ d : ℝ →L[ℝ] E, HasStrictFDerivAt f d x

theorem Smooth.deriv_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : Smooth f x) : ∃ v, HasDerivAt f v x := by
  obtain ⟨d,k⟩ := h
  exact ⟨_,k.hasFDerivAt.hasDerivAt⟩

theorem inverse_pair {f : ℝ × ℝ → ℝ} {d : ℝ × ℝ →L[ℝ] ℝ} {Y : ℝ → ℝ}
    (c : ContinuousAt Y a) (eq : ∀ᶠ t in 𝓝 a, f (t,Y t) = 0)
    (diff : HasStrictFDerivAt f d (a,Y a)) (nz : d (0,1) ≠ 0) : Smooth Y a := by
  let k := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod d
  let F (z : ℝ × ℝ) := (z.1,f z)
  have ker : k.toLinearMap.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr ?_
    rintro ⟨u,v⟩ h
    change (u,d (u,v)) = ((0,0) : ℝ × ℝ) at h
    obtain ⟨rfl,z⟩ := Prod.mk.inj h
    have e : v = 0 := by
      rw [show ((0,v):ℝ × ℝ) = v • ((0,1):ℝ × ℝ) by simp,map_smul,smul_eq_mul] at z
      exact (mul_eq_zero.mp z).resolve_right nz
    rw [e]
    rfl
  let i := ContinuousLinearEquiv.ofBijective k ker
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp ker)))
  have dF : HasStrictFDerivAt F (i : ℝ × ℝ →L[ℝ] ℝ × ℝ) (a,Y a) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.prodMk diff
  have inv := dF.to_localInverse
  have g : F (a,Y a) = (a,0) := Prod.ext rfl eq.self_of_nhds
  rw [g] at inv
  have h := inv.comp (f:=fun t => (t,0)) a
    ((hasStrictFDerivAt_id (𝕜:=ℝ) a).prodMk (hasStrictFDerivAt_const _ _))
  refine ⟨_,h.snd.congr_of_eventuallyEq ?_⟩
  have ev := (continuousAt_id.prodMk_nhds c).eventually dF.eventually_left_inverse
  filter_upwards [ev,eq] with t ht he
  rw [← show F (t,Y t) = (t,0) from Prod.ext rfl he]
  exact congrArg Prod.snd ht

variable {ρ : ℝ → R →+* ℝ}

def VarySmooth (ρ : ℝ → R →+* ℝ) (a : ℝ) :=
  ∀ r : R, Smooth (fun t => ρ t r) a

theorem VarySmooth.eval (h : VarySmooth ρ a) (p : R[X]) (x : ℝ) :
    ∃ d : ℝ × ℝ →L[ℝ] ℝ, HasStrictFDerivAt (fun z => up (ρ z.1) z.2 p) d (a,x) := by
  induction p using Polynomial.induction_on' with
  | add p q l r =>
    obtain ⟨_,hp⟩ := l
    obtain ⟨_,hq⟩ := r
    simp only [map_add]
    exact ⟨_,hp.fun_add hq⟩
  | monomial n r =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,up_C,up_X]
    obtain ⟨_,e⟩ := h r
    exact ⟨_,(e.comp (f:=Prod.fst) (a,x) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt).fun_mul
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt.pow _)⟩

theorem VarySmooth.extend (h : VarySmooth ρ a) {Y : ℝ → ℝ} (k : Smooth Y a) :
    VarySmooth (fun t => up (ρ t) (Y t)) a := by
  intro p
  obtain ⟨_,d⟩ := h.eval p (Y a)
  obtain ⟨_,e⟩ := k
  exact ⟨_,d.comp (f:=fun t => (t,Y t)) a ((hasStrictFDerivAt_id _).prodMk e)⟩

theorem VarySmooth.root (h : VarySmooth ρ a) {Y : ℝ → ℝ}
    (c : ContinuousAt Y a) (eq : ∀ᶠ t in 𝓝 a, up (ρ t) (Y t) p = 0)
    (nz : up (ρ a) (Y a) (derivative p) ≠ 0) : Smooth Y a := by
  obtain ⟨d,diff⟩ := h.eval p (Y a)
  refine inverse_pair (f:=fun z => up (ρ z.1) z.2 p) c eq diff ?_
  have deriv : HasDerivAt (fun t : ℝ => (a,t)) (0,1) (Y a) :=
    ((hasFDerivAt_const (𝕜:=ℝ) a (Y a)).prodMk (hasFDerivAt_id _)).hasDerivAt
  have t := diff.hasFDerivAt.comp_hasDerivAt (f:=fun t => (a,t)) (Y a) deriv
  have e := t.unique ((p.map (ρ a)).hasDerivAt (Y a))
  rw [e,derivative_map]
  exact nz

end Voronoi.RealAlgebra
