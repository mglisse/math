import Voronoi.Overlay.Dilate

/-!
# Separating the two ranges of distances
-/

namespace Voronoi.Overlay

open Finset Exponent Exponent.Count Timeline
open scoped Classical
noncomputable section

variable {α β E F : Type} [Fintype α] [LinearOrder α]
variable {M N : Finset (Finset α)} {H : Finset (α × α)}
variable {i j : Finset α} {e : α × α} {m n b c d L C q : ℕ} {K R J a : ℝ}
variable {u : Finset α → E} {v : Finset α → F}

theorem radius [Finite β] [MetricSpace E] (w : β → E) :
    ∃ R : ℝ, 0 < R ∧ ∀ i j, dist (w i) (w j) < R := by
  let f (z : β × β) := dist (w z.1) (w z.2)
  obtain ⟨r,h⟩ := (Set.finite_range f).bddAbove
  exact ⟨max 0 r + 1,add_pos_of_nonneg_of_pos (le_max_left ..) one_pos,
    fun i j => lt_add_of_le_of_pos ((h (Set.mem_range_self (f:=f) (i,j))).trans
      (le_max_right ..)) one_pos⟩

theorem separate [Finite β] [NormedAddCommGroup E] [NormedSpace ℝ E] (w : β → E) (R : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ i j, w i ≠ w j → R ≤ dist (a • w i) (a • w j) := by
  let f (z : β × β) := R / dist (w z.1) (w z.2)
  obtain ⟨r,h⟩ := (Set.finite_range f).bddAbove
  have t := lt_of_lt_of_le zero_lt_one (le_max_left 1 r)
  refine ⟨max 1 r,t,fun i j d => ?_⟩
  rw [distance t]
  exact (div_le_iff₀ (dist_pos.mpr d)).mp
    ((h (Set.mem_range_self (f:=f) (i,j))).trans (le_max_right ..))

theorem injective [NormedAddCommGroup E] [NormedSpace ℝ E] (p : 0 < a) {x y : E}
    (h : a • x = a • y) : x = y := by
  by_contra v
  have b := mul_pos p (dist_pos.mpr v)
  rw [←distance p,h,dist_self] at b
  exact lt_irrefl _ b

end
end Voronoi.Overlay
