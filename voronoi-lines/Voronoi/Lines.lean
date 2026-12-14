import Voronoi.Diagram
import Voronoi.Arbitrary.Upper
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# The exponent bound for affine lines with Euclidean distance

This is the public statement, with the input and the counted set expressed using
only Mathlib. We first verify that the internal representation by a unit vector
and an origin foot realizes every affine line, with exactly its metric distance.
-/

namespace Voronoi

open Exponent Exponent.Nearest

namespace Lines

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {i : AffineSubspace ℝ E} {s : Site E}

theorem realization (h : Module.finrank ℝ i.direction = 1) :
    ∃ s : Site E, Set.range s.atStation = (i : Set E) := by
  obtain ⟨p,hp⟩ := i.nonempty_iff_ne_bot.mpr (by
    rintro rfl
    rw [AffineSubspace.direction_bot,finrank_bot] at h
    exact zero_ne_one h)
  haveI : Nontrivial i.direction := (Module.finrank_pos_iff (R:=ℝ)).mp (by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : i.direction)
  let u := NormedSpace.normalize v
  have unit : ‖(u : E)‖ = 1 := (NormedSpace.norm_normalize hv : ‖u‖ = 1)
  have nz : u ≠ 0 := mt (NormedSpace.normalize_eq_zero_iff v).mp hv
  let q := p - inner ℝ p (u : E) • (u : E)
  have orth : inner ℝ q (u : E) = 0 := by
    unfold q
    rw [inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,unit,one_pow,mul_one,sub_self]
  have add (x : E) (m : x ∈ i) (t : ℝ) : x + t • (u : E) ∈ i := by
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction (i.direction.smul_mem t u.property) m
  have mem : q ∈ i := by
    unfold q
    rw [sub_eq_add_neg,← neg_smul]
    exact add _ hp _
  refine ⟨⟨q,u,unit,orth⟩,?_⟩
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact add q mem t
  · intro hx
    have d : x - q ∈ i.direction := AffineSubspace.vsub_mem_direction hx mem
    obtain ⟨t,e⟩ := exists_smul_eq_of_finrank_eq_one h nz ⟨x - q,d⟩
    have r : t • (u : E) = x - q := congrArg Subtype.val e
    exact ⟨t,show q + t • (u : E) = x by rw [r,add_sub_cancel]⟩

omit [FiniteDimensional ℝ E] in
theorem distance (g : Set.range s.atStation = (i : Set E)) (x : E) :
    Metric.infDist x (i : Set E) = ‖s.residual x‖ := by
  rw [← g]
  apply le_antisymm
  · have a : s.foot x ∈ Set.range s.atStation := ⟨_,rfl⟩
    exact (Metric.infDist_le_dist_of_mem a).trans_eq (dist_eq_norm _ _)
  · apply (Metric.le_infDist (Set.range_nonempty s.atStation)).mpr
    rintro _ ⟨t,rfl⟩
    rw [dist_eq_norm]
    exact le_of_sq_le_sq (s.closest x t) (norm_nonneg _)

variable {L : Finset (AffineSubspace ℝ E)} {F : ↥L → Site E}
variable (g : ∀ i : L, Set.range (F i).atStation = (i.val : Set E))

omit [FiniteDimensional ℝ E] in
include g in
theorem nearest_iff {x : E} (i : L) : i.val ∈ nearestLines L x ↔ i ∈ winners F x := by
  rw [exact_winners F x i]
  have e (j : L) : Metric.infDist x (i.val : Set E) ≤ Metric.infDist x (j.val : Set E) ↔
      (F j).score x ≤ (F i).score x := by
    rw [distance (g i),distance (g j),← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      Site.distance,Site.distance]
    constructor <;> intro k <;> linarith only [k]
  exact ⟨fun h j => (e j).mp (h.2 _ j.property),
    fun h => ⟨i.property,fun j hj => (e ⟨j,hj⟩).mpr (h ⟨j,hj⟩)⟩⟩

omit [FiniteDimensional ℝ E] in
include g in
theorem level (x : E) :
    {y | nearestLines L y = nearestLines L x} = region F (winners F x) := by
  ext y
  change nearestLines L y = nearestLines L x ↔ Exact F (winners F x) y
  constructor
  · intro h i
    rw [← nearest_iff g,← h,nearest_iff g,exact_winners F y i]
  · intro h
    have e := (exact_winners F y).unique h
    ext i
    by_cases b : i ∈ L
    · exact (nearest_iff g (x:=y) ⟨i,b⟩).trans
        ((by rw [e] : (⟨i,b⟩ : L) ∈ winners F y ↔ ⟨i,b⟩ ∈ winners F x).trans
          (nearest_iff g (x:=x) ⟨i,b⟩).symm)
    · simp [nearestLines,b]

omit [FiniteDimensional ℝ E] in
include g in
theorem diagram_eq : lineDiagram L = Prod.snd '' features F := by
  ext C
  constructor
  · rintro ⟨x,rfl⟩
    rw [level g]
    exact ⟨(_, _),⟨x,exact_winners F x,rfl⟩,rfl⟩
  · rintro ⟨D,⟨x,w,h⟩,rfl⟩
    exact ⟨x,by rw [level g,(exact_winners F x).unique w]; exact h⟩

omit [FiniteDimensional ℝ E] in
include g in
theorem diagram_card : (lineDiagram L).ncard = (features F).ncard := by
  rw [diagram_eq g]
  apply Set.InjOn.ncard_image
  rintro ⟨S,C⟩ ⟨x,h,p⟩ ⟨T,D⟩ ⟨y,k,q⟩ e
  change C = D at e
  change C = component F S x at p
  change D = component F T y at q
  have b : x ∈ component F T y := by rw [← q,← e,p]; exact h.mem
  exact Prod.ext (h.unique (member_exact b)) e

end Lines

/-- For every positive ε the number of connected features of the Euclidean
nearest-line Voronoi diagram is at most C(ε) n^(2+ε). This applies to every
nonempty finite set of affine lines, with no general-position hypothesis. -/
theorem line_voronoi_upper {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧
      ((lineDiagram L).ncard : ℝ) ≤ C * (L.card : ℝ) ^ ((2 : ℝ) + ε) := by
  obtain ⟨C,p,u⟩ := upper pos
  refine ⟨C,p,?_⟩
  intro L ne h
  choose F g using fun i : L => Lines.realization (h i.val i.property)
  have a : 1 ≤ Fintype.card ↥L := by simpa using Finset.card_pos.mpr ne
  obtain ⟨finite,bound⟩ := u a F
  refine ⟨by rw [Lines.diagram_eq g]; exact finite.image _,?_⟩
  rw [Lines.diagram_card g]
  simpa only [Fintype.card_coe] using bound

end Voronoi
