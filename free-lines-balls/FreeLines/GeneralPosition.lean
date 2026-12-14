import FreeLines.Atlas
import Mathlib.Tactic.LinearCombination
import FreeLines.Independent
import FreeLines.Vertex

/-!
# Transversality for algebraically independent centers

For every common tangent and any target velocities of the squared distances,
give each center a suitable transverse velocity. Extend these assignments to
the dual numbers, and read off the induced velocity of the line. This proves
surjectivity by differentiating polynomial identities only.
-/

open Function TrivSqZeroExt
noncomputable section
namespace FreeLines

variable {ι : Type*}

def Independent (P : ι → Space) : Prop :=
  AlgebraicIndependent ℚ fun x : ι × Fin 3 => P x.1 x.2

theorem independent_centers_dense [Fintype ι] : Dense {P : ι → Space | Independent P} := by
  let f (z : ι × Fin 3 → ℝ) (i : ι) : Space := WithLp.toLp 2 fun j => z (i,j)
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi (fun j => continuous_apply (i,j)))
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨P,hP⟩
  have hn : (f ⁻¹' U).Nonempty := ⟨fun ij => P ij.1 ij.2, hP⟩
  obtain ⟨z,hz,h⟩ := independent_dense.exists_mem_open (hu.preimage hc) hn
  exact ⟨f z,h,hz⟩

private def velocity (d : ℝ →+* DualNumber ℝ) (l : Chart) : Chart :=
  ((d l.1).snd,(d l.2.1).snd,(d l.2.2.1).snd,(d l.2.2.2).snd)

private def move (l : Chart) (p : Space) (r : ℝ) : Space :=
  point 0 (r/2 * (l.1 + l.2.1*p 0 - p 1))
    (r/2 * (l.2.2.1 + l.2.2.2*p 0 - p 2))

/-- The first coordinate of the center stays fixed. Its two transverse offsets
are scaled at rate -r/2 when the line is fixed, changing its residual at
rate -r times the denominator. The induced line variation compensates exactly. -/
private theorem derivative_motion (d : ℝ →+* DualNumber ℝ) (hd : ∀ t, (d t).fst = t)
    (l : Chart) (p : Space) (r : ℝ) (hp : ∀ j, (d (p j)).snd = move l p r j)
    (hz : residual l p = 0) :
    fderiv ℝ (fun z => residual z p) l (velocity d l) = r * denominator l := by
  have I := hasFDerivAt_id (𝕜 := ℝ) l
  have db := I.snd.fst
  have de := I.snd.snd.snd
  have dy := (I.fst.fun_add (db.mul_const (p 0))).sub_const (p 1)
  have dz := (I.snd.snd.fst.fun_add (de.mul_const (p 0))).sub_const (p 2)
  have dk := (de.fun_mul dy).fun_sub (db.fun_mul dz)
  have den := ((db.fun_mul db).const_add 1).fun_add (de.fun_mul de)
  have df := (((dy.fun_mul dy).fun_add (dz.fun_mul dz)).fun_add (dk.fun_mul dk)).fun_sub den
  have he : (d (residual l p)).snd = 0 := by rw [hz, map_zero, snd_zero]
  have h0 : (d (p 0)).snd = 0 := hp 0
  have h1 : (d (p 1)).snd = r/2 * (l.1 + l.2.1*p 0 - p 1) := hp 1
  have h2 : (d (p 2)).snd = r/2 * (l.2.2.1 + l.2.2.2*p 0 - p 2) := hp 2
  unfold residual test at he hz ⊢
  simp only [pow_two, map_mul, map_one, map_add, map_sub, snd_add, snd_sub,
    DualNumber.snd_mul, snd_one, fst_mul, fst_sub, fst_add, hd, h0, h1, h2] at he
  simp only [id_eq] at df
  simp only [pow_two]
  rw [df.fderiv]
  simp only [velocity, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', denominator]
  linear_combination he + r * hz

/-- All squared distances minus one, in the first-coordinate chart. -/
def excesses (P : ι → Space) (z : Chart) (i : ι) :=
  Metric.infDist (P i) (graph z : Set Space)^2 - 1

/-- Every common tangency is transverse, for any number of balls. -/
theorem Independent.surjective [Fintype ι] {P : ι → Space} (h : Independent P)
    (l : Chart) (ht : ∀ i, Metric.infDist (P i) (graph l : Set Space) = 1) :
    Surjective (fderiv ℝ (excesses P) l) := by
  let F (z : Chart) (i : ι) := residual z (P i)
  have df (i : ι) : DifferentiableAt ℝ (fun z => residual z (P i)) l :=
    ((residual_smooth.comp (show ContDiff ℝ 1 (fun z : Chart => (z,P i)) by
      fun_prop)).differentiable one_ne_zero l)
  have diff : DifferentiableAt ℝ F l := differentiableAt_pi.mpr df
  have dc : DifferentiableAt ℝ denominator l := by unfold denominator; fun_prop
  have z : F l = 0 := funext fun i => (residual_zero_iff _ _).mpr (ht i)
  have eq : excesses P = denominator⁻¹ • F := by
    ext x i
    change _ = (denominator x)⁻¹ * residual x (P i)
    rw [residual_eq, inv_mul_cancel_left₀ (denominator_pos x).ne']
    rfl
  intro v
  obtain ⟨d,hd,hv⟩ := independent_variation h
    (fun ij => move l (P ij.1) (v ij.1) ij.2)
  refine ⟨velocity d l, ?_⟩
  rw [eq, fderiv_smul (dc.inv (denominator_pos l).ne') diff, z]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_zero, add_zero, Pi.inv_apply]
  unfold F
  rw [fderiv_pi df]
  funext i
  rw [Pi.smul_apply, ContinuousLinearMap.pi_apply, smul_eq_mul,
    derivative_motion d hd l (P i) (v i) (fun j => hv (i,j)) (congrFun z i),
    mul_comm (v i), inv_mul_cancel_left₀ (denominator_pos l).ne']

theorem Independent.card_le [Fintype ι] {P : ι → Space} (h : Independent P)
    (l : Chart) (ht : ∀ i, Metric.infDist (P i) (graph l : Set Space) = 1) :
    Fintype.card ι ≤ 4 := by
  let D := (fderiv ℝ (excesses P) l).toLinearMap
  have le := LinearMap.finrank_range_le D
  rw [LinearMap.range_eq_top.mpr (show Surjective D from h.surjective l ht),
    finrank_top, Module.finrank_pi] at le
  simpa [Chart, Quad, Module.finrank_prod, Module.finrank_self] using le

theorem Independent.restrict {P : ι → Space} (h : Independent P)
    {r : ℕ} (q : Fin r ↪ ι) (e : Equiv.Perm (Fin 3)) :
    Independent (fun i => permute e (P (q i))) :=
  AlgebraicIndependent.comp (x := fun x : ι × Fin 3 => P x.1 x.2) h (Prod.map q e)
    (q.injective.prodMap e.injective)

/-- All contacts impose independent conditions in every graph chart. The
first clause is global and applies to arbitrary unoriented affine lines. -/
def GeneralPosition (P : ι → Space) : Prop :=
  ∀ (r : ℕ) (q : Fin r ↪ ι),
    (∀ L : Line, Module.finrank ℝ L.direction = 1 →
      (∀ i, Metric.infDist (P (q i)) (L : Set Space) = 1) → r ≤ 4) ∧
    ∀ (e : Equiv.Perm (Fin 3)) (z : Chart),
      (∀ i, Metric.infDist (permute e (P (q i))) (graph z : Set Space) = 1) →
      Surjective (fderiv ℝ (excesses (fun i => permute e (P (q i)))) z)

theorem Independent.generalPosition {P : ι → Space} (h : Independent P) :
    GeneralPosition P := by
  intro r q
  refine ⟨?_,fun e z => (h.restrict q e).surjective z⟩
  intro L hl ht
  obtain ⟨e,z,he⟩ := chart_cover hl
  suffices Fintype.card (Fin r) ≤ 4 by rwa [Fintype.card_fin] at this
  apply (h.restrict q e).card_le z
  intro i
  rw [← he, Metric.infDist_image (permute_isometry e), ht]

end FreeLines
