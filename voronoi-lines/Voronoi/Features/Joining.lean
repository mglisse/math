import Voronoi.Features.Winners

/-!
# Interpolation of all active score differences
-/

namespace Voronoi.Exponent.Nearest

open Set Filter Finset
open scoped Classical Topology

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : α → Site E} {S T U : Finset α} {i j a b : α} {x y z : E}

structure Arc (L : α → Site E) (T : Finset α) (y z : E) (g : ℝ → E) : Prop where
  cont : ContinuousOn g (Set.Icc 0 1)
  start : g 0 = y
  stop : g 1 = z
  outside : ∀ t ∈ Set.Icc (0:ℝ) 1, Outside L T (g t)
  linear : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i ∈ T, ∀ j ∈ T,
    (L i).score (g t) - (L j).score (g t) =
      (1-t) * ((L i).score y - (L j).score y) + t * ((L i).score z - (L j).score z)

theorem arcs [Fintype α] [CompleteSpace E] (h : Exact L T x) (q : Regular L T x) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ z ∈ V, ∃ g, Arc L T y z g := by
  obtain ⟨f,src,d⟩ := q.chart
  have t := f.map_source src
  have next : {w | Outside L T (f.symm w)} ∈ 𝓝 (f x) := by
    refine (f.continuousAt_symm t).preimage_mem_nhds (t:={w | Outside L T w}) ?_
    rw [f.left_inv src]
    exact outside_near h
  obtain ⟨r,p,b⟩ := Metric.mem_nhds_iff.mp (inter_mem (f.open_target.mem_nhds t) next)
  refine ⟨f.source ∩ f ⁻¹' Metric.ball (f x) r,
    inter_mem (f.open_source.mem_nhds src)
      ((f.continuousAt src).preimage_mem_nhds (Metric.ball_mem_nhds _ p)),?_⟩
  rintro y ⟨sy,uy⟩ z ⟨sz,uz⟩
  let c (t : ℝ) := (1-t) • f y + t • f z
  have inside (t) (ht : t ∈ Set.Icc (0:ℝ) 1) :=
    b (a:=c t) (convex_ball (f x) r (x:=f y) uy (y:=f z) uz
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _))
  have con : Continuous c := by unfold c; fun_prop
  refine ⟨f.symm ∘ c,f.continuousOn_symm.comp con.continuousOn (fun t ht => (inside t ht).1),
    ?_,?_,fun t ht => (inside t ht).2,?_⟩
  · simp [c,f.left_inv sy]
  · simp [c,f.left_inv sz]
  · intro l hl i hi j hj
    rw [d _ hi _ hj,d _ hi _ hj,d _ hi _ hj,Function.comp_apply,f.right_inv (inside l hl).1]
    unfold c
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]

theorem Weak.tied (h : Weak L S z) : z ∈ ties L S :=
  fun i hi j hj => le_antisymm (h j hj i) (h i hi j)

variable {g : ℝ → E}

theorem Arc.exact (a : Arc L T y z g) (sub : S ⊆ T) (ne : S.Nonempty)
    (hy : Exact L S y) (hz : Weak L S z) {t : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1) :
    Exact L S (g t) := by
  have tmem : t ∈ Set.Icc (0:ℝ) 1 := Set.Ico_subset_Icc_self ht
  apply Exact.of_ties ne
  · intro i hi j hj
    apply sub_eq_zero.mp
    rw [a.linear t tmem i (sub hi) j (sub hj),hy.tie hi hj,hz.tied i hi j hj]
    ring
  · intro i hi j hj
    by_cases k : j ∈ T
    · apply sub_pos.mp
      rw [a.linear t tmem i (sub hi) j k]
      exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr (hy.strict hi hj)))
        (mul_nonneg ht.1 (sub_nonneg.mpr (hz i hi j)))
    · exact a.outside t tmem i (sub hi) j k

theorem Arc.reaches (a : Arc L T y z g) (sub : S ⊆ T) (ne : S.Nonempty)
    (hy : y ∈ component L S x) (hz : Weak L S z) :
    z ∈ closure (component L S x) ∧ (Exact L S z → z ∈ component L S x) := by
  have pass : g '' Set.Ico (0:ℝ) 1 ⊆ region L S := by
    rintro _ ⟨t,ht,rfl⟩
    exact a.exact sub ne (member_exact hy) hz ht
  have cl := closure_Ico (zero_ne_one : (0:ℝ) ≠ 1)
  have joined := isPreconnected_Ico.image g (a.cont.mono Set.Ico_subset_Icc_self)
  have fm : y ∈ g '' Set.Ico (0:ℝ) 1 := ⟨0,⟨le_rfl,zero_lt_one⟩,a.start⟩
  unfold component at hy ⊢
  rw [connectedComponentIn_eq hy]
  constructor
  · apply closure_mono (joined.subset_connectedComponentIn fm pass)
    have c := a.cont
    rw [← cl] at c
    exact c.image_closure ⟨1,by rw [cl]; exact ⟨zero_le_one,le_rfl⟩,a.stop⟩
  · intro w
    have incl : g '' Set.Icc (0:ℝ) 1 ⊆ region L S := by
      rintro _ ⟨t,ht,rfl⟩
      rcases ht.2.eq_or_lt with rfl|b
      · rw [a.stop]
        exact w
      · exact pass ⟨_,⟨ht.1,b⟩,rfl⟩
    exact (isPreconnected_Icc.image g a.cont).subset_connectedComponentIn
      ⟨0,⟨le_rfl,zero_le_one⟩,a.start⟩ incl ⟨1,⟨zero_le_one,le_rfl⟩,a.stop⟩

end Voronoi.Exponent.Nearest
