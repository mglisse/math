import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.FunProp

/-!
# Persistence of simple zeros with open side conditions

We will vary a small scale first, then the whole tuple of centers. Both applications
need nonsingularity at the perturbed zero, in addition to the existence of that zero.
-/

open Filter Function
open scoped Topology

noncomputable section
namespace FreeLines

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On our square systems this says the Jacobian has full rank. -/
def Regular (f : V → V) (x : V) : Prop :=
  Injective (fderiv ℝ f x)

variable [FiniteDimensional ℝ V]

theorem Regular.equiv {f : V → V} {x : V} (h : Regular f x) :
    ∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = fderiv ℝ f x := by
  let d := (fderiv ℝ f x).toLinearMap
  have inj : Injective d := h
  exact ⟨(LinearEquiv.ofBijective d ⟨inj, LinearMap.surjective_of_injective inj⟩
    ).toContinuousLinearEquiv, rfl⟩

theorem Regular.eventually {f : V → V} {x : V} (h : Regular f x)
    (hf : ContDiff ℝ 1 f) : ∀ᶠ y in 𝓝 x, Regular f y := by
  letI := FiniteDimensional.complete ℝ V
  have op : IsOpen (Set.range (fun e : V ≃L[ℝ] V => (e : V →L[ℝ] V))) :=
    ContinuousLinearEquiv.isOpen
  have n := (hf.continuous_fderiv one_ne_zero).continuousAt.preimage_mem_nhds
    (op.mem_nhds h.equiv)
  filter_upwards [n] with y hy
  obtain ⟨e, he⟩ := hy
  unfold Regular
  rw [← he]
  exact e.injective

/-- If a square system is regular after smooth changes to the variables and
equations, it is regular in the original coordinates. -/
theorem Regular.middle {a g b : V → V} {x : V} (h : Regular (a ∘ g ∘ b) x)
    (ha : DifferentiableAt ℝ a (g (b x))) (hg : DifferentiableAt ℝ g (b x))
    (hb : DifferentiableAt ℝ b x) : Regular g (b x) := by
  unfold Regular at *
  rw [fderiv_comp x ha (hg.comp x hb), fderiv_comp x hg hb] at h
  have inj : Injective (fderiv ℝ b x) := fun i j hij =>
    h (by simp only [ContinuousLinearMap.comp_apply, hij])
  have sur : Surjective (fderiv ℝ b x).toLinearMap :=
    LinearMap.surjective_of_injective (f := (fderiv ℝ b x).toLinearMap) inj
  intro i j hij
  obtain ⟨p, rfl⟩ := sur i
  obtain ⟨q, rfl⟩ := sur j
  have e : p = q := h (by
    simp only [ContinuousLinearMap.comp_apply]
    exact congrArg (fderiv ℝ a (g (b x))) hij)
  rw [e]

omit [FiniteDimensional ℝ V] in
private theorem regular_block {F : E → V → V} {p : E} {x : V}
    (hf : DifferentiableAt ℝ (uncurry F) (p,x)) :
    Regular (fun z : E × V => (z.1, F z.1 z.2)) (p,x) ↔ Regular (F p) x := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := (p,x))).prodMk hf.hasFDerivAt
  have d : HasFDerivAt (F p)
      ((fderiv ℝ (uncurry F) (p,x)).comp (ContinuousLinearMap.inr ℝ E V)) x :=
    hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)
  unfold Regular
  change Injective (fderiv ℝ (fun z : E × V => (z.1, uncurry F z)) (p,x)) ↔ _
  rw [h.fderiv, d.fderiv, injective_iff_map_eq_zero, injective_iff_map_eq_zero]
  constructor
  · intro h v hv
    exact congrArg Prod.snd (h (0,v) (Prod.ext rfl hv))
  · rintro h ⟨u,v⟩ hv
    have hu : u = 0 := congrArg Prod.fst hv
    subst u
    exact Prod.ext rfl (h v (congrArg Prod.snd hv))

variable [FiniteDimensional ℝ E]

/-- A parameter near p still admits a regular zero, satisfying any conditions
which hold throughout a neighborhood of the original parameter and zero. -/
theorem persist {F : E → V → V} {p : E} {x : V} {P : E → V → Prop}
    (hf : ContDiff ℝ 1 (uncurry F)) (hx : F p x = 0) (hr : Regular (F p) x)
    (hP : ∀ᶠ z : E × V in 𝓝 (p,x), P z.1 z.2) :
    ∀ᶠ q in 𝓝 p, ∃ y, F q y = 0 ∧ Regular (F q) y ∧ P q y := by
  letI := FiniteDimensional.complete ℝ E
  letI := FiniteDimensional.complete ℝ V
  let f (z : E × V) := (z.1, F z.1 z.2)
  have smooth : ContDiff ℝ 1 f := contDiff_fst.prodMk hf
  have reg : Regular f (p,x) :=
    (regular_block (F := F) (hf.differentiable one_ne_zero _)).mpr hr
  obtain ⟨e, he⟩ := reg.equiv
  have der : HasStrictFDerivAt f (e : E × V →L[ℝ] E × V) (p,x) := by
    rw [he]
    exact smooth.hasStrictFDerivAt one_ne_zero
  have near : ∀ᶠ w in 𝓝 (f (p,x)), ∃ y, F w.1 y = w.2 ∧ Regular (F w.1) y ∧ P w.1 y := by
    rw [← der.map_nhds_eq_of_equiv, eventually_map]
    filter_upwards [reg.eventually smooth, hP] with z hz hp
    exact ⟨z.2, rfl, (regular_block (F := F) (hf.differentiable one_ne_zero _)).mp hz, hp⟩
  have t : Tendsto (fun q : E => (q, (0 : V))) (𝓝 p) (𝓝 (f (p,x))) := by
    rw [show f (p,x) = (p,0) from Prod.ext rfl hx]
    exact tendsto_id.prodMk_nhds tendsto_const_nhds
  exact t.eventually near

end FreeLines
