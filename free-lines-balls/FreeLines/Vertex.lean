import FreeLines.Geometry
import FreeLines.Persistence

/-!
# Free vertices

The definition of a vertex uses the differential of the tuple of squared
Euclidean distance excesses. The auxiliary certificate uses polynomials.
-/

open Filter Function
open scoped Topology

noncomputable section
namespace FreeLines

variable {ι : Type*}

def labels (q : Quad ι) : List ι := [q.1, q.2.1, q.2.2.1, q.2.2.2]

def four {α : Type*} (q : Quad ι) (f : ι → α) : Quad α :=
  (f q.1, f q.2.1, f q.2.2.1, f q.2.2.2)

def distances (q : Quad ι) (P : ι → Space) (l : Chart) : Chart :=
  four q (fun i => Metric.infDist (P i) (graph l : Set Space)^2 - 1)

/-- A free line transverse to four tangency hypersurfaces in the graph chart.
Other closed balls are missed strictly. -/
def Vertex (P : ι → Space) (L : Line) : Prop :=
  Module.finrank ℝ L.direction = 1 ∧ ∃ (l : Chart) (q : Quad ι),
    L = graph l ∧ (labels q).Nodup ∧
    (∀ i ∈ labels q, Metric.infDist (P i) (L : Set Space) = 1) ∧
    (∀ i ∉ labels q, 1 < Metric.infDist (P i) (L : Set Space)) ∧
    Regular (distances q P) l

def equations (q : Quad ι) (P : ι → Space) (l : Chart) : Chart :=
  four q (fun i => residual l (P i))

structure Certificate (q : Quad ι) (P : ι → Space) (l : Chart) : Prop where
  zero : equations q P l = 0
  regular : Regular (equations q P) l
  strict : ∀ i ∉ labels q, 0 < residual l (P i)

theorem residual_smooth : ContDiff ℝ 1 (fun z : Chart × Space => residual z.1 z.2) := by
  have he (i : Fin 3) : ContDiff ℝ 1 (fun z : Chart × Space => z.2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  unfold residual test
  fun_prop

theorem equations_smooth [Fintype ι] (q : Quad ι) :
    ContDiff ℝ 1 (uncurry (equations q)) := by
  have h (i : ι) : ContDiff ℝ 1 (fun z : (ι → Space) × Chart => residual z.2 (z.1 i)) :=
    residual_smooth.comp (show ContDiff ℝ 1 (fun z : (ι → Space) × Chart => (z.2, z.1 i))
      by fun_prop)
  exact (h _).prodMk ((h _).prodMk ((h _).prodMk (h _)))

theorem equations_at_smooth (q : Quad ι) (P : ι → Space) :
    ContDiff ℝ 1 (equations q P) := by
  have h (i : ι) : ContDiff ℝ 1 (fun l : Chart => residual l (P i)) :=
    residual_smooth.comp (contDiff_id.prodMk contDiff_const)
  exact (h _).prodMk ((h _).prodMk ((h _).prodMk (h _)))

theorem distances_eq (q : Quad ι) (P : ι → Space) :
    distances q P = denominator⁻¹ • equations q P := by
  funext l
  have h (i : ι) : (denominator l)⁻¹ * residual l (P i) =
      Metric.infDist (P i) (graph l : Set Space)^2 - 1 := by
    rw [residual_eq, inv_mul_cancel_left₀ (denominator_pos l).ne']
  exact Prod.ext (h _).symm (Prod.ext (h _).symm (Prod.ext (h _).symm (h _).symm))

theorem distances_smooth (q : Quad ι) (P : ι → Space) :
    ContDiff ℝ 1 (distances q P) := by
  have hd : ContDiff ℝ 1 denominator := by unfold denominator; fun_prop
  rw [distances_eq]
  exact (hd.inv (fun x => (denominator_pos x).ne')).smul (equations_at_smooth _ _)

variable {q : Quad ι} {P : ι → Space} {l : Chart}

theorem equations_zero_iff :
    equations q P l = 0 ↔ ∀ i ∈ labels q, residual l (P i) = 0 := by
  simp [equations, four, labels, Prod.mk_eq_zero]

theorem Certificate.mem_iff (h : Certificate q P l) (i : ι) :
    i ∈ labels q ↔ residual l (P i) = 0 :=
  ⟨equations_zero_iff.mp h.zero i, fun e => by
    by_contra hn
    exact (h.strict i hn).ne' e⟩

theorem Certificate.vertex (h : Certificate q P l) (hd : (labels q).Nodup) :
    Vertex P (graph l) := by
  refine ⟨graph_finrank _, l, q, rfl, hd,
    fun i hi => (residual_zero_iff _ _).mp ((h.mem_iff _).mp hi),
    fun i hi => (residual_pos_iff _ _).mp (h.strict _ hi), ?_⟩
  have dc : DifferentiableAt ℝ denominator l := by unfold denominator; fun_prop
  have df := (equations_at_smooth q P).differentiable one_ne_zero l
  unfold Regular
  rw [distances_eq, fderiv_smul (dc.inv (denominator_pos l).ne') df, h.zero]
  intro x y he
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_zero, add_zero, Pi.inv_apply] at he
  exact h.regular (smul_right_injective _ (inv_ne_zero (denominator_pos l).ne') he)

/-- With centers allowed to move independently, any open condition on a
certified line persists, together with the four prescribed contacts. -/
theorem Certificate.nearby [Fintype ι] (h : Certificate q P l) {W : Chart → Prop}
    (hw : ∀ᶠ m in 𝓝 l, W m) :
    ∀ᶠ Q in 𝓝 P, ∃ m, Certificate q Q m ∧ W m := by
  let side (Q : ι → Space) (m : Chart) :=
    (∀ i ∉ labels q, 0 < residual m (Q i)) ∧ W m
  have ne : ∀ᶠ z : (ι → Space) × Chart in 𝓝 (P,l), side z.1 z.2 := by
    unfold side
    apply Eventually.and _ (continuous_snd.continuousAt.eventually hw)
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ labels q
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    let f (z : (ι → Space) × Chart) := residual z.2 (z.1 i)
    have hc : Continuous f :=
      residual_smooth.continuous.comp (show Continuous
        (fun z : (ι → Space) × Chart => (z.2, z.1 i)) by fun_prop)
    have pos : 0 < f (P,l) := h.strict i hi
    have ep : ∀ᶠ z in 𝓝 (P,l), 0 < f z := hc.continuousAt.eventually (lt_mem_nhds pos)
    exact ep.mono (fun _ hz _ => hz)
  have ex := persist (F := equations q) (P := side) (p := P) (x := l)
    (equations_smooth q) h.zero h.regular ne
  apply ex.mono
  intro Q hQ
  obtain ⟨m, hm, hr, hp, hw'⟩ := hQ
  exact ⟨m, ⟨hm, hr, hp⟩, hw'⟩

end FreeLines
