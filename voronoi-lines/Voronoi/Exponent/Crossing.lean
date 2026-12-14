import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Sign changes and the middle bisector

This file formalizes the scalar crossing test used twice in §3.3
of EXPONENT.md. Positive derivative is needed only at zeros.
-/

namespace Voronoi.Exponent.Crossing

open Set Filter Topology

/-- All zeros in the prescribed closed interval are crossed upwards. -/
structure Up (f : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : ContinuousOn f (Icc a b)
  at_zero : ∀ t ∈ Icc a b, f t = 0 → ∃ d : ℝ, 0 < d ∧ HasDerivAt f d t

namespace Up

variable {f : ℝ → ℝ} {a b c d : ℝ}

theorem restrict (h : Up f a b) (hac : a ≤ c) (hdb : d ≤ b) : Up f c d :=
  ⟨h.cont.mono (Icc_subset_Icc hac hdb),fun t ht =>
    h.at_zero t (Icc_subset_Icc hac hdb ht)⟩

/-- A positive derivative gives a strictly negative value to the left of
a zero, however close the left endpoint may be. -/
theorem before {t r : ℝ} (ht : a < t) (zero : f t = 0) (hr : 0 < r)
    (deriv : HasDerivAt f r t) : ∃ x ∈ Ioo a t, f x < 0 := by
  have pos : ∀ᶠ x in 𝓝[<] t, 0 < slope f t x :=
    (deriv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)).eventually_const_lt hr
  have lo : ∀ᶠ x in 𝓝[<] t, a < x :=
    eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht))
  have hi : ∀ᶠ x in 𝓝[<] t, x < t := eventually_mem_set.mpr self_mem_nhdsWithin
  obtain ⟨x,hx,l,u⟩ := (pos.and (lo.and hi)).exists
  rw [slope_def_field,zero,sub_zero,div_pos_iff] at hx
  exact ⟨x,⟨l,u⟩,(hx.resolve_left fun h => (sub_neg.mpr u).not_ge h.2.le).1⟩

/-- The analogous strict sign on the right. -/
theorem after {t r : ℝ} (ht : t < b) (zero : f t = 0) (hr : 0 < r)
    (deriv : HasDerivAt f r t) : ∃ x ∈ Ioo t b, 0 < f x := by
  have pos : ∀ᶠ x in 𝓝[>] t, 0 < slope f t x :=
    (deriv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).eventually_const_lt hr
  have lo : ∀ᶠ x in 𝓝[>] t, t < x := eventually_mem_set.mpr self_mem_nhdsWithin
  have hi : ∀ᶠ x in 𝓝[>] t, x < b :=
    eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht))
  obtain ⟨x,hx,l,u⟩ := (pos.and (lo.and hi)).exists
  rw [slope_def_field,zero,sub_zero,div_pos_iff] at hx
  exact ⟨x,⟨l,u⟩,(hx.resolve_right fun h => (sub_pos.mpr l).not_ge h.2.le).1⟩

theorem positive (h : Up f a b) (hab : a ≤ b) (ha : 0 < f a) : 0 < f b := by
  by_contra! hneg
  let Z := Icc a b ∩ f ⁻¹' ({0} : Set ℝ)
  have closed : IsClosed Z :=
    h.cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have compact : IsCompact Z := isCompact_Icc.of_isClosed_subset closed inter_subset_left
  obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc' hab h.cont ⟨hneg,ha.le⟩
  obtain ⟨t,tm,hmin⟩ := compact.exists_isLeast ⟨x,hx,hfx⟩
  have htm : t ∈ Icc a b := tm.1
  have ht : f t = 0 := tm.2
  have hlt : a < t := htm.1.lt_of_ne (by rintro rfl; exact ha.ne ht.symm)
  obtain ⟨r,hr,hder⟩ := h.at_zero _ htm ht
  obtain ⟨y,hy,hfy⟩ := before hlt ht hr hder
  have hsub := Icc_subset_Icc (le_refl a) (hy.2.le.trans htm.2)
  obtain ⟨z,hz,hfz⟩ := intermediate_value_Icc' hy.1.le (h.cont.mono hsub) ⟨hfy.le,ha.le⟩
  exact (hz.2.trans_lt hy.2).not_ge (hmin ⟨hsub hz,hfz⟩)

/-- Strict persistence even starting exactly at a tie. -/
theorem positive_of_nonneg (h : Up f a b) (hab : a < b) (ha : 0 ≤ f a) : 0 < f b := by
  rcases ha.eq_or_lt with he | hp
  · obtain ⟨r,hr,hder⟩ := h.at_zero _ ⟨le_rfl,hab.le⟩ he.symm
    obtain ⟨x,hx,hfx⟩ := after hab he.symm hr hder
    exact (h.restrict hx.1.le le_rfl).positive hx.2.le hfx
  · exact h.positive hab.le hp

theorem negative_of_nonpos (h : Up f a b) (hab : a < b) (hb : f b ≤ 0) : f a < 0 := by
  by_contra! h'
  exact (h.positive_of_nonneg hab h').not_ge hb

theorem unique (h : Up f a b) (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (z₁ : f x = 0) (z₂ : f y = 0) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact (z₂.le.not_gt ((h.restrict hx.1 hy.2).positive_of_nonneg hxy z₁.ge)).elim
  · exact hxy
  · exact (z₁.le.not_gt ((h.restrict hy.1 hx.2).positive_of_nonneg hyx z₂.ge)).elim

end Up

section Transfer

variable {A B C D : ℝ → ℝ} {a b : ℝ}

/-- The first comparison of (7), starting at the right endpoint and
decreasing x to the middle root. -/
theorem left_pattern (order : a < b)
    (ab : Up (fun x => B x - A x) a b) (db : Up (fun x => D x - B x) a b)
    (tie : B b = A b) (loss : D b < B b) (middle : B a = C a) :
    B a < A a ∧ B a = C a ∧ D a < C a := by
  have x := ab.negative_of_nonpos order (sub_nonpos.mpr tie.le)
  have y := db.negative_of_nonpos order (sub_nonpos.mpr loss.le)
  exact ⟨sub_neg.mp x,middle,(sub_neg.mp y).trans_eq middle⟩

/-- The second comparison of (7), starting at the left endpoint and
increasing x to the middle root. -/
theorem right_pattern (order : a < b)
    (ca : Up (fun x => C x - A x) a b) (dc : Up (fun x => D x - C x) a b)
    (tie : D a = C a) (loss : A a < C a) (middle : B b = C b) :
    A b < B b ∧ B b = C b ∧ C b < D b := by
  have x := ca.positive order.le (sub_pos.mpr loss)
  have y := dc.positive_of_nonneg order (sub_nonneg.mpr tie.ge)
  exact ⟨(sub_pos.mp x).trans_eq middle.symm,middle,sub_pos.mp y⟩

/-- Along the bisector flow, the two outside gaps cannot have opposite
strict patterns at different times in either order. -/
theorem incompatible {g h : ℝ → ℝ} {s t : ℝ}
    (ga : Up g a b) (ha : Up h a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (gs : 0 < g s) (hs' : h s < 0) (gt : g t < 0) (ht' : 0 < h t) : False := by
  rcases le_total s t with le | le
  · exact gt.not_ge ((ga.restrict hs.1 ht.2).positive le gs).le
  · exact hs'.not_ge ((ha.restrict ht.1 hs.2).positive le ht').le

end Transfer

end Voronoi.Exponent.Crossing
