import Voronoi.Arbitrary.Marks

/-!
# Moving toward a shared foot
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

def Normal (L : α → Site R3) (T : Finset α) (v : R3) :=
  ∀ i ∈ T, inner ℝ (L i).u v = 0

theorem Normal.mono (h : Normal L T v) (sub : S ⊆ T) : Normal L S v := fun _ a => h _ (sub a)

theorem Normal.scale (h : Normal L T v) (t : ℝ) : Normal L T (t • v) := by
  intro i hi
  rw [real_inner_smul_right,h i hi,mul_zero]

theorem affine_gap (a b : Site R3) (x v : R3) (t : ℝ) (p : inner ℝ a.u v = 0) :
    a.score (x+t • v) - b.score (x+t • v) =
      (1-t)*(a.score x - b.score x) + t*(a.score (x+v) - b.score (x+v)) +
      t*(1-t)*(inner ℝ b.u v)^2/2 := by
  have g (i : Site R3) : i.score (x+v) =
      i.score x + inner ℝ (i.foot x) v + (inner ℝ i.u v)^2/2 := by
    simpa only [one_smul,one_mul] using expand_score i x v 1
  rw [expand_score,expand_score,g,g,p]
  ring

theorem exact_between (w : Exact L T x) (ne : T.Nonempty) (o : Normal L T v)
    (u : Weak L T (x+v)) (m : t ∈ Set.Ico (0:ℝ) 1) : Exact L T (x+t • v) := by
  apply Exact.of_ties ne
  · intro i hi j hj
    have e := le_antisymm (u j hj i) (u i hi j)
    apply sub_eq_zero.mp
    rw [affine_gap _ _ _ _ _ (o _ hi),w.tie hi hj,e,o _ hj]
    ring
  · intro i hi j hj
    apply sub_pos.mp
    rw [affine_gap _ _ _ _ _ (o _ hi)]
    have a := sub_pos.mpr (w.strict hi hj)
    have b := sub_nonneg.mpr (u i hi j)
    have c := sub_pos.mpr m.2
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos c a) (mul_nonneg m.1 b))
      (div_nonneg (mul_nonneg (mul_nonneg m.1 c.le) (sq_nonneg _)) (by norm_num))

namespace Cell

variable {C : Cell L}

theorem translate_member (m : x ∈ C.part) (ne : C.labels.Nonempty)
    (o : Normal L C.labels v) (g : Exact L C.labels (x+v)) : x+v ∈ C.part := by
  let f (t : ℝ) := x+t • v
  have cf : Continuous f := by unfold f; fun_prop
  have a : x ∈ f '' Set.Icc (0:ℝ) 1 := ⟨0,⟨le_rfl,zero_le_one⟩,by simp [f]⟩
  have b : x+v ∈ f '' Set.Icc (0:ℝ) 1 := ⟨1,⟨zero_le_one,le_rfl⟩,by simp [f]⟩
  refine C.move m (isPreconnected_Icc.image f cf.continuousOn) a ?_ b
  rintro _ ⟨t,mt,rfl⟩
  rcases mt.2.eq_or_lt with e|e
  · simpa only [f,e,one_smul] using g
  · exact exact_between (C.exact_at m) ne o g.weak ⟨mt.1,e⟩

theorem translate_tied [Fintype α] (m : x ∈ closure C.part)
    (ne : C.labels.Nonempty) (o : Normal L T v) (sub : C.labels ⊆ T)
    (w : x ∈ ties L T)
    (q : Exact L T (x+v)) : x+v ∈ closure C.part := by
  have same (i) (hi : i ∈ T) (j) (hj : j ∈ T) :
      inner ℝ (L i).p v = inner ℝ (L j).p v := by
    have e := q.tie hi hj
    simp only [Site.score,Site.station,inner_add_right,o _ hi,o _ hj,add_zero] at e
    have g := w i hi j hj
    simp only [Site.score,Site.station] at g
    linarith only [e,g]
  have at_end (y) (hy : y ∈ C.part) (outside : Outside L T (y+v)) :
      Exact L C.labels (y+v) := by
    have e (i) (hi : i ∈ T) : (L i).score (y+v) = (L i).score y + inner ℝ (L i).p v := by
      simp only [Site.score,Site.station,inner_add_right,o _ hi,add_zero]
      ring
    apply Exact.of_ties ne
    · intro i hi j hj
      rw [e _ (sub hi),e _ (sub hj),(C.exact_at hy).tie hi hj,same _ (sub hi) _ (sub hj)]
    · intro i hi j hj
      by_cases a : j ∈ T
      · rw [e _ (sub hi),e _ a,same _ (sub hi) _ a]
        exact add_lt_add_left ((C.exact_at hy).strict hi hj) _
      · exact outside i (sub hi) j a
  apply mem_closure_iff_nhds.mpr
  intro W h
  have f : Tendsto (fun z => z+v) (𝓝 x) (𝓝 (x+v)) := continuousAt_id.add continuousAt_const
  obtain ⟨y,⟨a,b⟩,hy⟩ := mem_closure_iff_nhds.mp m _
    (f.eventually ((eventually_mem_set.mpr h).and (outside_near q)))
  exact ⟨_,a,translate_member hy ne (o.mono sub) (at_end _ hy b)⟩

theorem translate_reached [Fintype α] (m : x ∈ closure C.part)
    (ne : C.labels.Nonempty) (o : Normal L T v) (w : Exact L T x)
    (q : Exact L T (x+v)) : x+v ∈ closure C.part := by
  exact translate_tied m ne o ((C.weak_at m).subset w) w.tied q

theorem approaches [Fintype α] (m : x ∈ closure C.part) (ne : C.labels.Nonempty)
    (o : Normal L T v) (w : Exact L T x) (q : Weak L T (x+v)) : x+v ∈ closure C.part := by
  let f (t : ℝ) := x+t • v
  have cf : Continuous f := by unfold f; fun_prop
  have sub := (C.weak_at m).subset w
  have g : f '' Set.Ico (0:ℝ) 1 ⊆ closure C.part := by
    rintro _ ⟨t,mt,rfl⟩
    exact translate_reached m ne (o.scale t) w (exact_between w (ne.mono sub) o q mt)
  have last : (1:ℝ) ∈ closure (Set.Ico (0:ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one,le_rfl⟩
  have a := image_closure_subset_closure_image cf (Set.mem_image_of_mem f last)
  simpa only [f,one_smul] using closure_minimal g isClosed_closure a

end Cell

end Voronoi.Arbitrary
