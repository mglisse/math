import Voronoi.Arbitrary.Singleton

/-!
# Spheres meeting all incident features and both sides of a continuing curve
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n G : ℕ}

theorem small_sphere {P : R3 → Prop} (h : ∀ᶠ z in 𝓝 x, P z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z, dist z x = t → P z := by
  obtain ⟨r,p,g⟩ := Metric.mem_nhds_iff.mp h
  have e : ∀ᶠ t in 𝓝 (0:ℝ), t < r := Iio_mem_nhds p
  filter_upwards [e.filter_mono nhdsWithin_le_nhds] with t m z d
  exact g (Metric.mem_ball.mpr (d.trans_lt m))

theorem Cell.meets_small {C : Cell L} (h : x ∈ closure C.part) (q : x ∉ C.part) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ y ∈ C.part, dist y x = t := by
  have p := dist_pos.mpr (show C.rep ≠ x from fun e => q (e ▸ C.inside))
  have g : ∀ᶠ t in 𝓝 (0:ℝ), t < dist C.rep x := Iio_mem_nhds p
  filter_upwards [g.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t m pos
  obtain ⟨y,hy,r⟩ := Metric.mem_closure_iff.mp h t pos
  have f : Continuous (fun z => dist z x) := continuous_id.dist continuous_const
  exact C.pre.intermediate_value hy C.inside f.continuousOn ⟨(dist_comm _ _).trans_le r.le,m.le⟩

theorem two_sides {Y : ℝ → R3} {F : R3 → ℝ} {P : R3 → Prop} (start : Y 0 = x)
    (h : ∀ᶠ s in 𝓝 (0:ℝ), F (Y s) = s ∧ P (Y s) ∧ ContinuousAt Y s) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ y z, y ≠ z ∧ dist y x = t ∧ dist z x = t ∧ P y ∧ P z := by
  obtain ⟨r,p,u⟩ := interval_near h
  have l := neg_neg_of_pos p
  have m : (0:ℝ) ∈ Set.Icc (-r) r := ⟨l.le,p.le⟩
  have z : F x = 0 := by rw [← start]; exact (u _ m).1
  have ne (s) (a : s ∈ Set.Icc (-r) r) (b : s ≠ 0) : 0 < dist (Y s) x :=
    dist_pos.mpr fun e => b (((u s a).1.symm.trans (congrArg F e)).trans z)
  have f : ContinuousOn (fun s => dist (Y s) x) (Set.Icc (-r) r) :=
    (show Continuous (fun z : R3 => dist z x) from continuous_id.dist continuous_const).comp_continuousOn
      (show ContinuousOn Y (Set.Icc (-r) r) from fun s a => (u s a).2.2.continuousWithinAt)
  have small : ∀ᶠ t in 𝓝 (0:ℝ), t < dist (Y (-r)) x ∧ t < dist (Y r) x :=
    inter_mem (Iio_mem_nhds (ne _ (Set.left_mem_Icc.mpr (l.trans p).le) l.ne))
      (Iio_mem_nhds (ne _ (Set.right_mem_Icc.mpr (l.trans p).le) p.ne'))
  filter_upwards [small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t e pt
  have a : dist (Y 0) x < t := by rw [start,dist_self]; exact pt
  obtain ⟨s,hs,es⟩ := intermediate_value_Icc' l.le
    (f.mono (Set.Icc_subset_Icc_right p.le)) (show t ∈ Set.Icc _ _ from ⟨a.le,e.1.le⟩)
  obtain ⟨w,hw,ew⟩ := intermediate_value_Icc p.le
    (f.mono (Set.Icc_subset_Icc_left l.le)) (show t ∈ Set.Icc _ _ from ⟨a.le,e.2.le⟩)
  have q := u s ⟨hs.1,hs.2.trans p.le⟩
  have v := u w ⟨l.le.trans hw.1,hw.2⟩
  refine ⟨_,_,?_,es,ew,q.2.1,v.2.1⟩
  intro b
  have eq := q.1.symm.trans ((congrArg F b).trans v.1)
  have zero := le_antisymm hs.2 (eq.trans_ge hw.1)
  rw [zero] at es
  exact a.ne es

variable [Fintype α]

theorem Continues.both (c : Continues L T x) (e : Exact L T x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ y z, y ≠ z ∧ dist y x = t ∧ dist z x = t ∧
      Exact L T y ∧ Exact L T z := by
  obtain ⟨U,sub,h,w⟩ := c
  obtain ⟨g⟩ := h.curve
  have q := (show Continues L T x from ⟨U,sub,h,w⟩).win e sub h
  refine two_sides (F:=g.z) g.start ?_
  filter_upwards [g.local_data,g.tend.eventually q] with s m k
  exact ⟨m.2.1,k m.1,m.2.2⟩

private theorem avoid_distances (W : Finset ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∉ W := by
  have g : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ r ∈ W, t ≠ r := by
    refine W.eventually_all.mpr ?_
    intro r _
    by_cases b : r = 0
    · subst r
      filter_upwards [self_mem_nhdsWithin] with t m
      exact (show 0 < t from m).ne'
    · have e : ∀ᶠ t in 𝓝 (0:ℝ), t ≠ r := isOpen_ne.mem_nhds (Ne.symm b)
      exact e.filter_mono nhdsWithin_le_nhds
  exact g.mono fun t f m => f t m rfl

structure Slice (L : α → Site R3) (x : R3) (t : ℝ) : Prop where
  pos : 0 < t
  outside : ∀ y, dist y x = t → Outside L (winners L x) y
  clear : ∀ y, dist y x = t → ¬ Listed L y
  meets : ∀ C : Cell L, x ∈ closure C.part → x ∉ C.part → ∃ y ∈ C.part, dist y x = t
  both : Good L x → ∃ y z, y ≠ z ∧ dist y x = t ∧ dist z x = t ∧
    Exact L (winners L x) y ∧ Exact L (winners L x) z

variable [Nonempty α]

theorem Slice.sub (s : Slice L x t) (m : dist y x = t) : winners L y ⊆ winners L x := by
  obtain ⟨i,hi⟩ := (exact_winners L x).nonempty
  intro j hj
  by_contra g
  exact (s.outside y m i hi j g).not_ge ((exact_winners _ _).win hj i)

omit [Nonempty α] in
theorem slices (c : Allowance (Fintype.card α) d G) (lines : Distinct L) (x : R3) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Slice L x t := by
  obtain ⟨A,e,_⟩ := listed c lines
  have g : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ C : Cell L, x ∈ closure C.part → x ∉ C.part →
      ∃ y ∈ C.part, dist y x = t := by
    refine eventually_all.mpr ?_
    intro C
    by_cases q : x ∈ closure C.part ∧ x ∉ C.part
    · exact (Cell.meets_small q.1 q.2).mono fun _ m _ _ => m
    · exact Eventually.of_forall fun _ a b => False.elim (q ⟨a,b⟩)
  have b : ∀ᶠ t in 𝓝[>] (0:ℝ), Good L x → ∃ y z, y ≠ z ∧ dist y x = t ∧ dist z x = t ∧
      Exact L (winners L x) y ∧ Exact L (winners L x) z := by
    by_cases h : Good L x
    · exact (h.2.both (exact_winners L x)).mono fun _ m _ => m
    · exact Eventually.of_forall fun _ q => False.elim (h q)
  filter_upwards [self_mem_nhdsWithin,g,b,small_sphere (outside_near (exact_winners L x)),
    avoid_distances (A.image (fun z => dist z x))] with t pt meets both out free
  have clear (y) (m : dist y x = t) : ¬ Listed L y := by
    intro l
    have u : y ∈ (A : Set R3) := by rw [e]; exact l
    exact free (mem_image.mpr ⟨_,u,m⟩)
  exact ⟨pt,out,clear,meets,both⟩

end Voronoi.Arbitrary
