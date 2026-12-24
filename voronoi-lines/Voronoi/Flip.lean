import Voronoi.Flip.Steps
import Voronoi.ContactPoints

/-!
# Sharp travel scales for angular repetitions
-/

namespace Voronoi
open scoped Classical
open Exponent Flip

/-- Each of the m coordinates supplies a perfect matching of the lines.
Every designated edge wins throughout the list of n separated angular windows.
The angular threshold H can be arbitrarily small with a fixed factor A³
in the travel test, even with arbitrarily small transverse drift on each pair. -/
theorem line_voronoi_flip :
    ∀ (m n : ℕ) (ε K : ℝ), 0 < ε → ε ≤ 1 → 2 ≤ K →
    ∃ (ι : Type) (_ : Fintype ι) (E : Finset (ι × ι)) (A : ℝ)
      (N : EuclideanSpace ℝ (Fin 3)) (l u : Fin n → ℝ),
    Fintype.card ι = 2^m ∧ 2*E.card = m*Fintype.card ι ∧
    (∀ e ∈ E, e.1 ≠ e.2 ∧ (e.2,e.1) ∉ E) ∧
    1 < A ∧ ‖N‖ = 1 ∧ (∀ k, 0 < l k ∧ l k < u k ∧ u k ≤ ε) ∧
    (∀ ⦃k j⦄, k < j → K*u k ≤ l j) ∧
    ∀ M : ℝ, 1 ≤ M → ∃ (H : ℝ) (L : ι → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
      (v : ι → EuclideanSpace ℝ (Fin 3)) (nz : ∀ i, Nonempty (L i)),
    0 < H ∧ (∀ k, M*H < l k) ∧
    (∀ i, Module.finrank ℝ (L i).direction = 1 ∧ v i ∈ (L i).direction ∧ ‖v i‖ = 1) ∧
    (∀ i j, i ≠ j → Disjoint (L i : Set (EuclideanSpace ℝ (Fin 3))) (L j : Set (EuclideanSpace ℝ (Fin 3))) ∧
      |inner ℝ (v i) (v j)| < 1) ∧
    let q := fun i (X : EuclideanSpace ℝ (Fin 3)) =>
      letI := nz i
      (EuclideanGeometry.orthogonalProjection (L i) X : EuclideanSpace ℝ (Fin 3))
    ∀ e ∈ E, ∀ k, ∃ X : EuclideanSpace ℝ (Fin 3),
      let r := dist X (q e.1 X)
      let θ := dist (r⁻¹ • (X-q e.1 X)) N
      0 < r ∧ θ ∈ Set.Ioo (l k) (u k) ∧ ‖q e.1 X‖ < A ∧ r*θ < A ∧
      dist (q e.2 X) (q e.1 X) < ε*r*H ∧ A*H < A^3*r*θ^2 ∧
      ‖q e.1 X‖ * dist (v e.1) (v e.2) < ε*(r*θ) ∧
      ∀ i, (∀ j, Metric.infDist X (L i : Set (EuclideanSpace ℝ (Fin 3))) ≤ Metric.infDist X (L j : Set (EuclideanSpace ℝ (Fin 3)))) ↔
        i = e.1 ∨ i = e.2 := by
  intro m n ε K pe sm big
  obtain ⟨ι,_,⟨g⟩⟩ := patterns pe m
  obtain ⟨d,pos,cap,gap⟩ := bands n pe sm big
  obtain ⟨A,p,win⟩ := g.window Frame.euclidean pe pos
  refine ⟨ι,inferInstance,g.E,A,Frame.euclidean.N,fun k => 1/(2*d k),fun k => 3/d k,
    g.size,g.count,g.oriented,p,Frame.euclidean.normN,?_,gap,?_⟩
  · intro k
    have e : 0 < d k := by linarith only [pos k]
    refine ⟨by positivity,?_,cap k⟩
    rw [div_lt_div_iff₀ (by positivity) e]
    linarith
  intro M _
  obtain ⟨H,S,h,low,sk,w⟩ := win M
  let L (i) := Lines.affine (S i)
  have rg (i) : Set.range (S i).atStation = (L i : Set _) := Lines.affine_range _
  letI nz (i) : Nonempty (L i) :=
    ⟨⟨_,show (S i).atStation 0 ∈ (L i : Set _) by rw [← rg]; exact ⟨0,rfl⟩⟩⟩
  refine ⟨H,L,fun i => (S i).u,nz,h,low,fun i => ⟨Lines.dimension _,?_,(S i).unit⟩,
    fun i j ne => ⟨?_,abs_lt.mpr (sk.angle i j ne)⟩,?_⟩
  · unfold L Lines.affine
    rw [AffineSubspace.direction_mk']
    exact Submodule.subset_span (by simp)
  · rw [← rg,← rg,Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    exact sk.disjoint _ _ ne x y e.symm
  intro q e h k
  obtain ⟨X,⟨pr,st,loc,sz,ch,ga,mo,strict⟩,tie⟩ := w e h k
  have eq (i) : q i X = (S i).foot X := Lines.projection (rg _) _
  refine ⟨X,?_⟩
  simp only [eq,dist_eq_norm]
  refine ⟨pr,st,loc,sz,ch,ga,mo,?_⟩
  intro i
  have iff (j) : Metric.infDist X (L i : Set _) ≤ Metric.infDist X (L j : Set _) ↔
      (S j).score X ≤ (S i).score X := by
    rw [Lines.distance (rg i),Lines.distance (rg j),← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      Site.distance,Site.distance]
    constructor <;> intro t <;> linarith only [t]
  simp_rw [iff]
  have first (j) : (S j).score X ≤ (S e.1).score X := by
    by_cases v : j = e.1 ∨ j = e.2
    · rcases v with rfl|rfl <;> exact le_of_eq (by first | rfl | exact tie.symm)
    · exact (strict j (fun p => v (.inl p)) (fun p => v (.inr p))).le
  constructor
  · intro v
    by_contra! contra
    exact (strict i contra.1 contra.2).not_ge (v _)
  · rintro (rfl|rfl)
    · exact first
    · exact fun j => (first j).trans_eq tie

end Voronoi
