import Voronoi.Features.Joining

/-!
# Charging a component to a largest tie on its closure
-/

namespace Voronoi.Exponent.Nearest

open Set Filter Finset
open scoped Classical Topology

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : α → Site E} {S T U : Finset α} {i j a b : α} {x y z : E}

variable {p r : E} [Fintype α]

structure Peak (L : α → Site E) (S : Finset α) (p : E) (T : Finset α) (x : E) : Prop where
  reached : x ∈ closure (component L S p)
  wins : Exact L T x
  largest : ∀ U z, z ∈ closure (component L S p) → Exact L U z → U.card ≤ T.card

theorem peak (h : Exact L S p) : ∃ T x, Peak L S p T x := by
  let V := Finset.univ.filter fun T => ∃ x ∈ closure (component L S p), Exact L T x
  have ne : V.Nonempty := ⟨S,mem_filter.mpr ⟨mem_univ _,p,subset_closure h.mem,h⟩⟩
  obtain ⟨T,ht,d⟩ := V.exists_max_image Finset.card ne
  obtain ⟨x,hx,w⟩ := (mem_filter.mp ht).2
  exact ⟨T,x,hx,w,fun U z m g => d U (mem_filter.mpr ⟨mem_univ _,z,m,g⟩)⟩

omit [Fintype α] in
theorem Peak.subset (h : Peak L S p T x) : S ⊆ T := (weak_closure h.reached).subset h.wins

theorem Peak.also (h : Peak L S p T x) (ne : S.Nonempty)
    (hy : y ∈ ties L T) (c : y ∈ closure (component L S p)) : Peak L S p T y := by
  have w := exact_winners L y
  have f := weak_closure c
  obtain ⟨i,hi⟩ := ne
  have sub : T ⊆ winners L y := fun j hj =>
    (w j).mpr fun k => (f i hi k).trans_eq (hy i (h.subset hi) j hj)
  have e := Finset.eq_of_subset_of_card_le sub (h.largest _ _ c w)
  exact ⟨c,e.symm ▸ w,h.largest⟩

variable [CompleteSpace E]

theorem near_component (c : x ∈ closure (component L S p)) (ne : S.Nonempty)
    (w : Exact L T x) (q : Regular L T x) :
    ∀ᶠ z in 𝓝 x, (Weak L S z → z ∈ closure (component L S p)) ∧
                  (Exact L S z → z ∈ component L S p) := by
  obtain ⟨V,hV,d⟩ := arcs w q
  obtain ⟨y,hy,m⟩ := mem_closure_iff_nhds.mp c V hV
  have sub := (weak_closure c).subset w
  filter_upwards [hV] with z hz
  obtain ⟨g,a⟩ := d y hy z hz
  exact ⟨fun h => (a.reaches sub ne m h).1,fun h => (a.reaches sub ne m h.weak).2 h⟩

/-- Two components of the same stratum cannot have this regular
point in both of their closures. -/
theorem incident_unique (ne : S.Nonempty) (w : Exact L T x) (q : Regular L T x)
    (c : x ∈ closure (component L S p)) (d : x ∈ closure (component L S r)) :
    component L S p = component L S r := by
  obtain ⟨y,h,m⟩ := mem_closure_iff_nhds.mp d _ (near_component c ne w q)
  have a : y ∈ component L S p := h.2 (member_exact m)
  exact (connectedComponentIn_eq a).trans (connectedComponentIn_eq m).symm

/-- At maximum cardinality the entire connected piece of the
unrestricted equality locus containing the peak belongs to the
closure of the original component. -/
theorem Peak.propagate (h : Peak L S p T x) (ne : S.Nonempty)
    (reg : ∀ z, Exact L T z → Regular L T z)
    {V : Set E} (pre : IsPreconnected V) (sub : V ⊆ ties L T) (hx : x ∈ V) (hy : y ∈ V) :
    y ∈ closure (component L S p) := by
  let C := closure (component L S p)
  have local_step (z) (hz : z ∈ V) : ∀ᶠ u in 𝓝[V] z, (z ∈ C ↔ u ∈ C) := by
    by_cases c : z ∈ C
    · have a := h.also ne (sub hz) c
      have m := near_component c ne a.wins (reg _ a.wins)
      filter_upwards [m.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin,
        (outside_near a.wins).filter_mono nhdsWithin_le_nhds] with u hu v g
      have b := Exact.of_ties (ne.mono h.subset) (sub v) g
      exact iff_of_true c (hu.1 fun _ hi => b.win (h.subset hi))
    · have cl : IsClosed C := isClosed_closure
      filter_upwards [mem_nhdsWithin_of_mem_nhds (cl.isOpen_compl.mem_nhds c)] with u h
      exact iff_of_false c h
  exact (pre.induction₂ (fun z u => z ∈ C ↔ u ∈ C) local_step
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy).mp h.reached

theorem Peak.path (h : Peak L S p T x) (ne : S.Nonempty) (g : Generic L)
    (j : JoinedIn (ties L T) x y) : y ∈ closure (component L S p) :=
  h.propagate ne (fun _ => g.regular) (isPreconnected_range j.somePath.continuous)
    (by rintro _ ⟨t,rfl⟩; exact j.somePath_mem t)
    ⟨0,j.somePath.source⟩ ⟨1,j.somePath.target⟩

end Voronoi.Exponent.Nearest
