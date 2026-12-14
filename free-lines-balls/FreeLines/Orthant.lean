import FreeLines.Vertex

/-!
# A boundary vertex really is a corner

The four squared distance excesses supply local coordinates on line space.
On their common coordinate neighborhood the free set becomes the nonnegative
orthant and its fourfold contact stratum consists of a single point.
-/

open Filter
open scoped Topology
noncomputable section
namespace FreeLines

variable {ι : Type*}

def Free (P : ι → Space) (L : Line) : Prop :=
  ∀ i, 1 ≤ Metric.infDist (P i) (L : Set Space)

private theorem four_iff {q : Quad ι} {f : ι → ℝ} :
    0 ≤ four q f ↔ ∀ i ∈ labels q, 0 ≤ f i := by
  change (0 ≤ f q.1 ∧ 0 ≤ f q.2.1 ∧ 0 ≤ f q.2.2.1 ∧ 0 ≤ f q.2.2.2) ↔ _
  simp [labels]

private theorem distances_nonneg_iff {q : Quad ι} {P : ι → Space} (z : Chart) :
    0 ≤ distances q P z ↔ ∀ i ∈ labels q, 1 ≤ Metric.infDist (P i) (graph z : Set Space) := by
  unfold distances
  rw [four_iff]
  simp only [sub_nonneg, one_le_sq_iff₀ Metric.infDist_nonneg]

private theorem distances_zero_iff {q : Quad ι} {P : ι → Space} (z : Chart) :
    distances q P z = 0 ↔ ∀ i ∈ labels q, Metric.infDist (P i) (graph z : Set Space) = 1 := by
  rw [distances_eq]
  change (denominator z)⁻¹ • equations q P z = 0 ↔ _
  rw [smul_eq_zero,
    or_iff_right (inv_ne_zero (denominator_pos z).ne'), equations_zero_iff]
  simp_rw [residual_zero_iff]

/-- The order on Chart is componentwise, so 0 ≤ φ m describes a closed
four-dimensional orthant. The change of coordinates maps the entire open
source homeomorphically to its open target. -/
def Corner (P : ι → Space) (L : Line) : Prop :=
  ∃ (l : Chart) (q : Quad ι) (φ : OpenPartialHomeomorph Chart Chart),
    L = graph l ∧ (labels q).Nodup ∧ l ∈ φ.source ∧ φ l = 0 ∧
    ∀ z ∈ φ.source, φ z = distances q P z ∧
      (∀ i ∉ labels q, 1 < Metric.infDist (P i) (graph z : Set Space)) ∧
      (Free P (graph z) ↔ 0 ≤ φ z) ∧
      ((∀ i ∈ labels q, Metric.infDist (P i) (graph z : Set Space) = 1) ↔ z = l)

theorem Vertex.corner [Finite ι] {P : ι → Space} {L : Line} (h : Vertex P L) :
    Corner P L := by
  obtain ⟨_,l,q,rfl,hq,ht,hu,hr⟩ := h
  have hc : ∀ᶠ z in 𝓝 l, ∀ i ∉ labels q, 1 < Metric.infDist (P i) (graph z : Set Space) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ labels q
    · exact Eventually.of_forall fun _ h => (h hi).elim
    have pos := (residual_pos_iff l (P i)).mpr (hu i hi)
    have c : Continuous (fun z => residual z (P i)) :=
      residual_smooth.continuous.comp (continuous_id.prodMk continuous_const)
    exact (c.continuousAt.eventually (lt_mem_nhds pos)).mono
      fun _ hz _ => (residual_pos_iff _ _).mp hz
  obtain ⟨U,hU,ho,hl⟩ := eventually_nhds_iff.mp hc
  obtain ⟨e,he⟩ := hr.equiv
  have hd : HasStrictFDerivAt (distances q P) (e : Chart →L[ℝ] Chart) l := by
    rw [he]
    exact (distances_smooth _ _).hasStrictFDerivAt one_ne_zero
  let φ := (hd.toOpenPartialHomeomorph _).restrOpen U ho
  have hφ : l ∈ φ.source := ⟨hd.mem_toOpenPartialHomeomorph_source, hl⟩
  have eq : φ l = 0 := (distances_zero_iff l).mpr ht
  refine ⟨l,q,φ,rfl,hq,hφ,eq,fun z hz => ⟨rfl,hU z hz.2,?_,?_⟩⟩
  · rw [show φ z = distances q P z from rfl, distances_nonneg_iff]
    refine ⟨fun h i _ => h i,fun h i => ?_⟩
    by_cases hi : i ∈ labels q
    · exact h i hi
    · exact (hU z hz.2 i hi).le
  · rw [← distances_zero_iff, ← show φ z = distances q P z from rfl, ← eq]
    exact φ.injOn.eq_iff hz hφ

end FreeLines
