import FreeLines.Geometry

/-!
# Coverage by graph charts

Permuting the coordinate axes lets any unoriented affine line be written as
a graph over the first coordinate, without changing distances to centers.
-/

noncomputable section
namespace FreeLines

def permute (e : Equiv.Perm (Fin 3)) (p : Space) : Space :=
  WithLp.toLp 2 (fun i => p (e i))

theorem permute_isometry (e : Equiv.Perm (Fin 3)) : Isometry (permute e) := by
  apply Isometry.of_dist_eq
  intro p q
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  exact Equiv.sum_comp e (fun i => dist (p i) (q i) ^ 2)

private theorem parametric {L : Line} (h : Module.finrank ℝ L.direction = 1) :
    ∃ (p u : Space) (i : Fin 3), u i = 1 ∧ ∀ q, q ∈ L ↔ ∃ t : ℝ, t • u + p = q := by
  have hn : L.direction ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at h
    contradiction
  obtain ⟨p,hp⟩ := L.nonempty_iff_ne_bot.mpr (fun e => hn (by rw [e, AffineSubspace.direction_bot]))
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv' (by ext j; exact h j)
  let u := (v i)⁻¹ • v
  have hu : u i = 1 := inv_mul_cancel₀ hi
  have nz : u ≠ 0 := fun g => one_ne_zero (hu.symm.trans (congrArg (fun z : Space => z i) g))
  have d : ℝ ∙ u = L.direction := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr (L.direction.smul_mem _ hv))
    ((finrank_span_singleton nz).trans h.symm)
  refine ⟨p,u,i,hu,fun q => ?_⟩
  have eq : AffineSubspace.mk' p (ℝ ∙ u) = L := d ▸ AffineSubspace.mk'_eq hp
  conv_lhs => rw [← eq]
  simp only [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton,
    eq_sub_iff_add_eq]

theorem chart_cover {L : Line} (h : Module.finrank ℝ L.direction = 1) :
    ∃ (e : Equiv.Perm (Fin 3)) (z : Chart),
      permute e '' (L : Set Space) = (graph z : Set Space) := by
  obtain ⟨p,u,i,hi,mem⟩ := parametric h
  let e := Equiv.swap 0 i
  have he : u (e 0) = 1 := by rw [show e 0 = i from Equiv.swap_apply_left 0 i, hi]
  let z : Chart := (p (e 1) - u (e 1)*p (e 0), u (e 1),
    p (e 2) - u (e 2)*p (e 0), u (e 2))
  have id (t : ℝ) : eval z (t + p (e 0)) = permute e (t • u + p) := by
    ext j
    fin_cases j
    · change t + p (e 0) = t*u (e 0) + p (e 0)
      rw [he, mul_one]
    · change p (e 1) - u (e 1)*p (e 0) + u (e 1)*(t+p (e 0)) = t*u (e 1) + p (e 1)
      ring
    · change p (e 2) - u (e 2)*p (e 0) + u (e 2)*(t+p (e 0)) = t*u (e 2) + p (e 2)
      ring
  refine ⟨e,z,Set.ext fun q => ?_⟩
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨t,rfl⟩ := (mem w).mp hw
    exact mem_graph.mpr ⟨_,id t⟩
  · intro hq
    obtain ⟨x,rfl⟩ := mem_graph.mp hq
    refine ⟨_,(mem _).mpr ⟨x - p (e 0),rfl⟩,?_⟩
    rw [← id, sub_add_cancel]

end FreeLines
