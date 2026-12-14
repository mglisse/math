import Voronoi.Rounding.Selection

/-!
# A finite family of directed interval covers
-/

namespace Voronoi.Rounding

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {φ : α → ι → ι}
variable {p : ι → ℝ} {w : α → ι → ℝ} {a b k n C D K : ℕ}

abbrev Plan (φ : α → ι → ι) (B : α × α → Finset ι) :=
  {s : (α × α → Finset ι) × (α → Finset ι) // Covers φ B s.1 s.2}

namespace Plan

variable (J : Plan φ B)

def tickets (x y : α) : Finset ι :=
  (J.val.1 (x,y) ∪ J.val.1 (y,x)).image (φ x)

def live (x y : α) (t : ι) : ℝ :=
  if ∃ i ∈ J.tickets x y, t ∈ window (J.val.2 x) i then 1 else 0

def degree (x : α) (t : ι) := ∑ y, J.live x y t
def total : ℕ := ∑ x, ∑ y, (J.tickets x y).card

def left (x : α) (i : ι) : ι :=
  (window (J.val.2 x) i).min' ⟨i,center _ _⟩

def starts (x y : α) (t : ι) : ℕ :=
  ((J.tickets x y).filter (fun i => J.left x i ≤ t)).card

omit [Fintype α]

theorem live_nonneg (x y : α) (t : ι) : 0 ≤ J.live x y t := by
  unfold live
  split <;> simp

theorem live_yes {x y : α} {t i : ι} (a : i ∈ J.tickets x y)
    (b : t ∈ window (J.val.2 x) i) : J.live x y t = 1 :=
  if_pos ⟨i,a,b⟩

theorem demand {x y : α} {t : ι} (h : t ∈ B (x,y)) : 1 ≤ J.live x y (φ x t) + J.live y x (φ y t) := by
  obtain ⟨i,m,l|l⟩ := J.property _ t h
  · rw [J.live_yes (x:=x) (y:=y) (mem_image_of_mem _ (mem_union.mpr (.inl m))) l]
    exact le_add_of_nonneg_right (J.live_nonneg _ _ _)
  · rw [J.live_yes (x:=y) (y:=x) (mem_image_of_mem _ (mem_union.mpr (.inr m))) l]
    exact le_add_of_nonneg_left (J.live_nonneg _ _ _)

theorem started (x y : α) (t : ι) : J.live x y t ≤ (J.starts x y t : ℝ) := by
  unfold live
  split
  next h =>
    obtain ⟨i,m,g⟩ := h
    exact_mod_cast (show 1 ≤ J.starts x y t from
      card_pos.mpr ⟨i,mem_filter.mpr ⟨m,min'_le _ _ g⟩⟩)
  next => positivity

theorem starts_mono (x y : α) {t u : ι} (h : t ≤ u) : J.starts x y t ≤ J.starts x y u := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans h⟩

/-- The rise in an adjacency indicator is bounded by the number of
intervals starting during the time elapsed. -/
theorem rise (x y : α) {t u : ι} (h : t ≤ u) :
    J.live x y u + (J.starts x y t : ℝ) ≤ J.live x y t + (J.starts x y u : ℝ) := by
  have sm : (J.starts x y t : ℝ) ≤ J.starts x y u := by exact_mod_cast J.starts_mono x y h
  by_cases a : ∃ i ∈ J.tickets x y, u ∈ window (J.val.2 x) i
  · obtain ⟨i,m,l⟩ := a
    rw [J.live_yes m l]
    by_cases q : J.left x i ≤ t
    · have d : t ∈ window (J.val.2 x) i := between (min'_mem _ _) l q h
      rw [J.live_yes m d]
      exact add_le_add_right sm _
    · have r : 1 + J.starts x y t ≤ J.starts x y u := by
        rw [add_comm]
        apply card_lt_card
        refine ssubset_iff_of_subset ?_ |>.mpr
          ⟨i,mem_filter.mpr ⟨m,min'_le _ _ l⟩,fun e => q (mem_filter.mp e).2⟩
        intro j hj
        exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.trans h⟩
      exact (show 1 + (J.starts x y t : ℝ) ≤ J.starts x y u by exact_mod_cast r).trans
        (le_add_of_nonneg_left (J.live_nonneg _ _ _))
  · rw [show J.live x y u = 0 from if_neg a]
    exact add_le_add (J.live_nonneg _ _ _) sm

end Plan

end
end Voronoi.Rounding
