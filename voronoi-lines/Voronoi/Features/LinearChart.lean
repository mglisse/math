import Voronoi.Exponent.ExactSets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Local coordinates for a transverse tie
-/

namespace Voronoi.Exponent.Nearest

open Set Filter Finset
open scoped Classical Topology

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : α → Site E} {S T U : Finset α} {i j a b : α} {x y z : E}

theorem score_strict (p : Site E) (x : E) :
    HasStrictFDerivAt p.score (innerSL ℝ (p.foot x)) x := by
  have a : HasStrictFDerivAt (fun y => inner ℝ p.p y) (innerSL ℝ p.p) x :=
    (innerSL ℝ p.p).hasStrictFDerivAt
  have b : HasStrictFDerivAt p.station (innerSL ℝ p.u) x :=
    (innerSL ℝ p.u).hasStrictFDerivAt
  have d := (a.sub_const (‖p.p‖^2/2)).fun_add ((b.pow 2).const_mul (1/2))
  convert d using 1
  · funext y
    unfold Site.score
    ring
  · ext v
    simp [Site.foot,Site.atStation]
    ring

theorem score_cont (p : Site E) : Continuous p.score :=
  continuous_iff_continuousAt.mpr fun x => (score_strict p x).continuousAt

/-- Full rank of the differential of the equality equations.
Changing all scores by the same amount is immaterial. -/
def Regular (L : α → Site E) (T : Finset α) (x : E) :=
  ∀ c : α → ℝ, ∃ d : E, ∀ i ∈ T, ∀ j ∈ T,
    inner ℝ ((L i).foot x - (L j).foot x) d = c i - c j

noncomputable def errorTerm (p : Site E) (x y : E) :=
  p.score y - inner ℝ (p.foot x) y

theorem error_strict (p : Site E) (x : E) :
    HasStrictFDerivAt (errorTerm p x) (0 : E →L[ℝ] ℝ) x := by
  have d := (score_strict p x).fun_sub (innerSL ℝ (p.foot x)).hasStrictFDerivAt
  rw [sub_self] at d
  exact d

noncomputable def chartMap (L : α → Site E) (T : Finset α) (x : E) (v : α → E) (y : E) :=
  y + ∑ k ∈ T, errorTerm (L k) x y • v k

theorem chart_strict (L : α → Site E) (T : Finset α) (x : E) (v : α → E) :
    HasStrictFDerivAt (chartMap L T x v) (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := by
  have e (k) : HasStrictFDerivAt (fun y => errorTerm (L k) x y • v k)
      (0 : E →L[ℝ] E) x := by
    convert (error_strict (L k) x).smul_const (v k) using 1
    ext
    simp
  have d := (hasStrictFDerivAt_id (𝕜:=ℝ) x).fun_add
    (HasStrictFDerivAt.fun_sum (u:=T) fun k _ => e k)
  rw [Finset.sum_const_zero,add_zero] at d
  exact d

theorem Regular.chart [CompleteSpace E] (h : Regular L T x) :
    ∃ f : OpenPartialHomeomorph E E, x ∈ f.source ∧ ∀ i ∈ T, ∀ j ∈ T, ∀ y : E,
      (L i).score y - (L j).score y =
      inner ℝ ((L i).foot x - (L j).foot x) (f y) := by
  have basis (k : α) := h fun i => if k = i then 1 else 0
  choose v pair using basis
  have d := chart_strict L T x v
  refine ⟨d.toOpenPartialHomeomorph _,d.mem_toOpenPartialHomeomorph_source,?_⟩
  intro i hi j hj y
  rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe,chartMap,inner_add_right,
    inner_sum]
  simp_rw [real_inner_smul_right,fun k => pair k i hi j hj,mul_sub]
  rw [Finset.sum_sub_distrib]
  simp [hi,hj,errorTerm,inner_sub_left]
  ring

end Voronoi.Exponent.Nearest
