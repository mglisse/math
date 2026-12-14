import Voronoi.Exponent.Geometry
import Voronoi.Exponent.Crossing
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Crossing a strip on a bisector

This proves the passage argument of §3.3 in EXPONENT.md. The open set
U is a set of flow times on which the coordinate and velocity bounds
have been verified. In an application it can have extra inequalities,
for instance the width of the neighborhood in the root coordinate.
The barrier condition says that such inequalities cannot be the cause
of an exit through the interior of the rectangle.
-/

namespace Voronoi.Exponent.Passage

open Set Filter Topology

section Strip

variable {U : Set ℝ} {x y : ℝ → ℝ} {R a b L v : ℝ}

structure Strip (U : Set ℝ) (x y : ℝ → ℝ) (R a b L v : ℝ) : Prop where
  openSet : IsOpen U
  start : 0 ∈ U
  init : a < y 0 ∧ y 0 < b
  range : ∀ t ∈ closure U, |x t - x 0| ≤ R ∧ y t ∈ Icc a b
  barrier : ∀ t ∈ closure U, |x t - x 0| < R → y t ∈ Ioo a b → t ∈ U
  contX : ContinuousOn x (closure U)
  contY : ContinuousOn y (closure U)
  speed : ∀ t ∈ U, DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ y t ∧
    |deriv x t| ≤ L ∧ v ≤ deriv y t
  positive : 0 < v
  budget : L * (b-a) < R*v

/-- The first exit or a given time, whichever comes first. -/
theorem first_exit (hU : IsOpen U) (start : 0 ∈ U) {T : ℝ} (pos : 0 < T) :
    ∃ t ∈ Ioc (0:ℝ) T, Ico 0 t ⊆ U ∧ Icc 0 t ⊆ closure U ∧ (t ∉ U ∨ t = T) := by
  let Z := Icc 0 T ∩ (Uᶜ ∪ {T})
  have compact : IsCompact Z :=
    isCompact_Icc.inter_right (hU.isClosed_compl.union isClosed_singleton)
  have last : T ∈ Z := ⟨⟨pos.le,le_rfl⟩,Or.inr rfl⟩
  obtain ⟨t,tm,hmin⟩ := compact.exists_isLeast ⟨T,last⟩
  have bound : t ∈ Icc 0 T := tm.1
  have done : t ∉ U ∨ t = T := tm.2
  have tp : 0 < t := bound.1.lt_of_ne (by
    rintro rfl
    exact done.elim (fun h => h start) pos.ne)
  have inside : Ico 0 t ⊆ U := by
    intro s hs
    by_contra h
    exact hs.2.not_ge (hmin ⟨⟨hs.1,hs.2.le.trans bound.2⟩,Or.inl h⟩)
  have full : Icc 0 t ⊆ closure U := by
    rw [← closure_Ico tp.ne]
    exact closure_mono inside
  exact ⟨t,⟨tp,bound.2⟩,inside,full,done⟩

namespace Strip

/-- Quantitative passage to the far y-side before the x-coordinate
can leave its prescribed interval. -/
theorem upper (h : Strip U x y R a b L v) :
    ∃ t : ℝ, 0 < t ∧ Icc 0 t ⊆ closure U ∧ y t = b := by
  have vp := h.positive
  have lp : 0 ≤ L := (abs_nonneg _).trans (h.speed 0 h.start).2.2.1
  have ab := h.init.1.trans h.init.2
  let T := (b-a)/v
  have tp : 0 < T := div_pos (sub_pos.mpr ab) vp
  obtain ⟨t,ht,inside,full,done⟩ := first_exit h.openSet h.start tp
  have openInside : Ioo 0 t ⊆ U := Ioo_subset_Ico_self.trans inside
  obtain ⟨p,hp,ep⟩ := exists_deriv_eq_slope x ht.1 (h.contX.mono full)
    (fun s hs => (h.speed s (openInside hs)).1.differentiableWithinAt)
  obtain ⟨q,hq,eq⟩ := exists_deriv_eq_slope y ht.1 (h.contY.mono full)
    (fun s hs => (h.speed s (openInside hs)).2.1.differentiableWithinAt)
  have bx := (h.speed p (openInside hp)).2.2.1
  have by' := (h.speed q (openInside hq)).2.2.2
  rw [ep, sub_zero,abs_div,abs_of_pos ht.1,div_le_iff₀ ht.1] at bx
  rw [eq, sub_zero,le_div_iff₀ ht.1] at by'
  have tx : |x t - x 0| < R := by
    have budget : L*T < R := by
      unfold T
      rw [← mul_div_assoc,div_lt_iff₀ vp]
      exact h.budget
    exact (bx.trans (mul_le_mul_of_nonneg_left ht.2 lp)).trans_lt budget
  have ty : a < y t := by linarith only [mul_pos vp ht.1,h.init.1,by']
  have mem := full (show t ∈ Icc 0 t from ⟨ht.1.le,le_rfl⟩)
  have le := (h.range t mem).2.2
  refine ⟨t,ht.1,full,le.eq_of_not_lt ?_⟩
  intro lt
  have late := done.resolve_left (not_not.mpr (h.barrier t mem tx ⟨ty,lt⟩))
  have time : v*t = b-a := by rw [late]; unfold T; field_simp
  linarith only [le,by',time,h.init.1]

/-- At the far side the flow has passed any graph in the open
strip that started above it. -/
theorem meet (h : Strip U x y R a b L v) (g : ℝ → ℝ)
    (cont : ContinuousOn g (Icc (x 0-R) (x 0+R)))
    (interior : ∀ u ∈ Icc (x 0-R) (x 0+R), a < g u ∧ g u < b)
    (start : y 0 ≤ g (x 0)) :
    ∃ t : ℝ, 0 ≤ t ∧ Icc 0 t ⊆ closure U ∧ y t = g (x t) := by
  obtain ⟨t,pos,full,far⟩ := h.upper
  have maps : MapsTo x (Icc 0 t) (Icc (x 0-R) (x 0+R)) := by
    intro s hs
    obtain ⟨lo,hi⟩ := abs_le.mp (h.range s (full hs)).1
    exact ⟨by linarith, by linarith⟩
  have gap := (h.contY.mono full).sub (cont.comp (h.contX.mono full) maps)
  have bound := (interior _ (maps (show t ∈ Icc 0 t from ⟨pos.le,le_rfl⟩))).2
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc pos.le gap
    ⟨sub_nonpos.mpr start, sub_nonneg.mpr (bound.le.trans_eq far.symm)⟩
  exact ⟨s,hs.1,(Icc_subset_Icc le_rfl hs.2).trans full,sub_eq_zero.mp eq⟩

/-- Negate both the flow time and the height to travel in the other
direction. -/
theorem reverse (h : Strip U x y R a b L v) :
    Strip ((fun t : ℝ => -t) ⁻¹' U) (fun t => x (-t)) (fun t => -y (-t)) R (-b) (-a) L v := by
  let f (t : ℝ) := -t
  have cf : Continuous f := continuous_neg
  have map : MapsTo f (closure (f ⁻¹' U)) (closure U) :=
    closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage cf)
  refine ⟨h.openSet.preimage cf,by simpa using h.start,?_,?_,?_,?_,?_,?_,h.positive,?_⟩
  · simp only [neg_zero,neg_lt_neg_iff]
    exact ⟨h.init.2,h.init.1⟩
  · intro t ht
    obtain ⟨hx,hy,hz⟩ := h.range _ (map ht)
    simp only [neg_zero,neg_le_neg_iff,mem_Icc]
    exact ⟨hx,hz,hy⟩
  · intro t ht hx hy
    simp only [neg_zero] at hx
    exact h.barrier _ (map ht) hx ⟨neg_lt_neg_iff.mp hy.2,neg_lt_neg_iff.mp hy.1⟩
  · exact h.contX.comp cf.continuousOn map
  · exact (h.contY.comp cf.continuousOn map).neg
  · intro t ht
    obtain ⟨hx,hy,bx,by'⟩ := h.speed (-t) ht
    have d := (hasDerivAt_id' t).neg
    have gx : HasDerivAt (fun t => x (-t)) (deriv x (-t)*(-1)) t :=
      hx.hasDerivAt.comp t d
    have gy : HasDerivAt (fun t => -y (-t)) (-(deriv y (-t)*(-1))) t :=
      (hy.hasDerivAt.comp t d).neg
    refine ⟨gx.differentiableAt,gy.differentiableAt,?_,?_⟩
    · rw [gx.deriv,mul_neg_one,abs_neg]; exact bx
    · rw [gy.deriv,mul_neg_one,neg_neg]; exact by'
  · linarith only [h.budget]

/-- Every continuous graph strictly between the two y-sides meets
the orbit, in one of the two time directions. -/
theorem meet_either (h : Strip U x y R a b L v) (g : ℝ → ℝ)
    (cont : ContinuousOn g (Icc (x 0-R) (x 0+R)))
    (interior : ∀ u ∈ Icc (x 0-R) (x 0+R), a < g u ∧ g u < b) :
    ∃ t : ℝ, Icc (min t 0) (max t 0) ⊆ closure U ∧ y t = g (x t) := by
  rcases le_total (y 0) (g (x 0)) with ha | hb
  · obtain ⟨t,ht,full,eq⟩ := h.meet g cont interior ha
    exact ⟨t,by simpa [min_eq_right ht,max_eq_left ht] using full,eq⟩
  · have c : ContinuousOn (fun s => -g s) (Icc (x (-0)-R) (x (-0)+R)) := by
      simpa using cont.neg
    have i : ∀ s ∈ Icc (x (-0)-R) (x (-0)+R), -b < -g s ∧ -g s < -a := by
      intro s hs
      have hh := interior s (by simpa using hs)
      exact ⟨neg_lt_neg hh.2,neg_lt_neg hh.1⟩
    obtain ⟨t,ht,full,eq⟩ := h.reverse.meet (fun s => -g s) c i
      (by simpa using neg_le_neg hb)
    have map : MapsTo (fun t : ℝ => -t) (closure ((fun t : ℝ => -t) ⁻¹' U)) (closure U) :=
      closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage continuous_neg)
    refine ⟨-t,?_,neg_injective eq⟩
    rw [min_eq_left (neg_nonpos.mpr ht), max_eq_right (neg_nonpos.mpr ht)]
    intro s hs
    have ne : -s ∈ Icc (0:ℝ) t := ⟨neg_nonneg.mpr hs.2,neg_le.mp hs.1⟩
    simpa using map (full ne)

end Strip

end Strip

section Bisector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p : ℝ → E} {B C : Site E} {U : Set ℝ}

/-- The acute-angle hypothesis is only needed at triple ties on
the actual middle bisector. -/
def Acute (p : ℝ → E) (U : Set ℝ) (i B C : Site E) : Prop :=
  ∀ t ∈ closure U, B.score (p t) = C.score (p t) → i.score (p t) = B.score (p t) →
    0 < inner ℝ (i.foot (p t)-B.foot (p t)) (i.foot (p t)-C.foot (p t))

theorem upward (flow : Flow.Solves B C p) (tie : B.score (p 0) = C.score (p 0))
    {i : Site E} (acute : Acute p U i B C) {s t : ℝ} (inside : Icc s t ⊆ closure U) :
    Crossing.Up (fun z => i.score (p z)-B.score (p z)) s t := by
  constructor
  · have cont : Continuous (fun z => i.score (p z)-B.score (p z)) :=
      continuous_iff_continuousAt.mpr fun z => (i.gap_deriv B (flow z)).continuousAt
    exact cont.continuousOn
  · intro z hz h
    have eq := sub_eq_zero.mp h
    exact ⟨_,acute z (inside hz) (Flow.stays flow tie z) eq,Flow.outside flow i eq⟩

/-- The two-parameter bisector test. A flow starting at one transferred
pattern cannot pass through a strip occupied by a continuous graph
with the other pattern. Chart-specific estimates supply the strip
bounds and the acuteness at outside ties. -/
theorem crossing_impossible (A D : Site E) {x y : ℝ → ℝ} {R a b L v : ℝ}
    (flow : Flow.Solves B C p) (tie : B.score (p 0) = C.score (p 0))
    (angA : Acute p U A B C) (angD : Acute p U D B C)
    (strip : Strip U x y R a b L v) (g : ℝ → ℝ)
    (cont : ContinuousOn g (Icc (x 0-R) (x 0+R)))
    (interior : ∀ u ∈ Icc (x 0-R) (x 0+R), a < g u ∧ g u < b)
    (start : A.score (p 0) < B.score (p 0) ∧ B.score (p 0) < D.score (p 0))
    (graph : ∀ t ∈ closure U, y t = g (x t) →
      B.score (p t) < A.score (p t) ∧ D.score (p t) < B.score (p t)) : False := by
  obtain ⟨t,inside,meet⟩ := strip.meet_either g cont interior
  have ht : t ∈ Icc (min t 0) (max t 0) := ⟨min_le_left _ _,le_max_left _ _⟩
  have hz : (0:ℝ) ∈ Icc (min t 0) (max t 0) := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨a',d'⟩ := graph t (inside ht) meet
  exact Crossing.incompatible (upward flow tie angA inside) (upward flow tie angD inside)
    ht hz (sub_pos.mpr a') (sub_neg.mpr d') (sub_neg.mpr start.1) (sub_pos.mpr start.2)

end Bisector

end Voronoi.Exponent.Passage
