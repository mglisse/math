import Voronoi.Levels.Order

/-!
# Compact sections just above a strict minimum
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {C : Cell L} {A : Finset (Cell L)}

variable {W : Set R3}

structure Cut (C : Cell L) (o : R3) (t : ℝ) (W : Set R3) where
  sectionSet : Set R3
  compact : IsCompact sectionSet
  hits : ∃ y ∈ sectionSet, y ∈ C.part
  sub : sectionSet ⊆ W
  reached : sectionSet ⊆ closure C.part
  height : ∀ y ∈ sectionSet, H o y = t
  near : ∀ y ∈ sectionSet, ∀ᶠ z in 𝓝 y, z ∈ C.part → H o z = t → z ∈ sectionSet

theorem sphere_gap (p : 0 < r)
    (strict : ∀ y ∈ Metric.closedBall x r, y ∈ closure C.part → y ≠ x → H o x < H o y) :
    ∀ᶠ t in 𝓝 (H o x), ∀ z ∈ Metric.sphere x r, z ∈ closure C.part → t < H o z := by
  let S := Metric.sphere x r ∩ closure C.part
  by_cases ne : S.Nonempty
  · obtain ⟨z,⟨a,b⟩,q⟩ := ((isCompact_sphere x r).inter_right isClosed_closure).exists_isMinOn
      ne (height_cont o).continuousOn
    have d : dist z x = r := Metric.mem_sphere.mp a
    have e := strict z (Metric.mem_closedBall.mpr d.le) b (dist_pos.mp (p.trans_eq d.symm))
    filter_upwards [gt_mem_nhds e] with t m y l k
    exact lt_of_lt_of_le m (q (show y ∈ S from ⟨l,k⟩))
  · exact Eventually.of_forall fun _ z a b => (ne ⟨z,a,b⟩).elim

theorem cut_level (h : x ∈ closure C.part) (p : 0 < r) (d : r < dist C.rep x)
    (l : H o x < t) (v : Metric.closedBall x r ⊆ W)
    (high : ∀ z ∈ Metric.sphere x r, z ∈ closure C.part → t < H o z) :
    Nonempty (Cut C o t W) := by
  let f (z : R3) := max (H o z - t) (dist z x - r)
  have c : Continuous f := by unfold f; fun_prop
  have neg : f x < 0 := max_lt (sub_neg.mpr l) (sub_neg.mpr (by simpa))
  obtain ⟨z,a,b⟩ := mem_closure_iff_nhds.mp h _ (c.continuousAt.tendsto.eventually_lt_const neg)
  have pos : 0 ≤ f C.rep := (sub_nonneg.mpr d.le).trans (le_max_right _ _)
  obtain ⟨y,m,e⟩ := C.pre.intermediate_value b C.inside c.continuousOn
    (Set.mem_Icc.mpr ⟨(show f z < 0 from a).le,pos⟩)
  obtain ⟨u,w⟩ := max_le_iff.mp (show f y ≤ 0 from e.le)
  have fy := sub_nonpos.mp u
  have dy := sub_nonpos.mp w
  have small : dist y x < r := dy.lt_of_ne (fun eq =>
    fy.not_gt (high _ (Metric.mem_sphere.mpr eq) (subset_closure m)))
  have ht : H o y = t := fy.eq_or_lt.resolve_right fun r =>
    e.not_lt (max_lt (sub_neg.mpr r) (sub_neg.mpr small))
  let D := (Metric.closedBall x r ∩ closure C.part) ∩ {y | H o y = t}
  refine ⟨D,((isCompact_closedBall _ _).inter_right isClosed_closure).inter_right
    (isClosed_eq (height_cont _) continuous_const),⟨y,⟨⟨Metric.mem_closedBall.mpr dy,
      subset_closure m⟩,ht⟩,m⟩,fun _ e => v e.1.1,fun _ e => e.1.2,fun _ e => e.2,?_⟩
  intro u hu
  have z : u ∈ Metric.ball x r := Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hu.1.1).lt_of_ne fun eq =>
      (high _ (Metric.mem_sphere.mpr eq) hu.1.2).ne' hu.2)
  filter_upwards [Metric.isOpen_ball.mem_nhds z] with w hw m h
  exact ⟨⟨Metric.ball_subset_closedBall hw,subset_closure m⟩,h⟩

theorem cuts (h : x ∈ closure C.part) (q : x ∉ C.part) (v : W ∈ 𝓝 x)
    (g : ∀ᶠ y in 𝓝 x, y ∈ closure C.part → y ≠ x → H o x < H o y) :
    ∀ᶠ t in 𝓝[>] (H o x), Nonempty (Cut C o t W) := by
  have p := dist_pos.mpr (show C.rep ≠ x from fun e => q (e ▸ C.inside))
  obtain ⟨r,l,u⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (g.and (eventually_mem_set.mpr v))
  let s := min r (dist C.rep x / 2)
  have sp : 0 < s := lt_min l (half_pos p)
  have sub : Metric.closedBall x s ⊆ Metric.closedBall x r :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have a := sphere_gap (C:=C) (o:=o) (x:=x) sp (fun _ m => (u (sub m)).1)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds a] with t e b
  exact cut_level h sp ((min_le_right _ _).trans_lt (half_lt_self p)) e
    (fun _ m => (u (sub m)).2) b

end Voronoi.Levels
