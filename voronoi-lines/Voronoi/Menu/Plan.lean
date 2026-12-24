import Voronoi.Menu.Desk

/-!
# How fast coverage can increase
-/

namespace Voronoi.Menu

open Finset Timeline Rounding
open scoped Classical
noncomputable section

variable {α β κ ι : Type} {n m k b r C D M L : ℕ}
variable {v : β → α} {x : α} {e : β} {i j t : ι} {z : κ}

variable [Fintype ι] [LinearOrder ι]
variable {ask : Atom κ β ι → Atom κ β ι → Prop}
variable {P : α → Finset ι} {A : β → Finset ι} {R : Finset κ}

namespace Plans

variable (J : Plans v ask)

def left (e : β) (i : ι) : ι :=
  (window (J.marks (v e)) i).min' ⟨i,center _ _⟩

def starts (e : β) (t : ι) : ℕ :=
  ((J.tickets e).filter (fun i => J.left e i ≤ t)).card



theorem live_nonneg (e : β) (t : ι) : 0 ≤ J.live e t := by
  unfold live Seen
  split <;> simp

theorem live_yes {e : β} {t i : ι} (a : i ∈ J.tickets e)
    (b : t ∈ window (J.marks (v e)) i) : J.live e t = 1 :=
  if_pos ⟨i,a,b⟩

theorem started (e : β) (t : ι) : J.live e t ≤ (J.starts e t : ℝ) := by
  unfold live Seen
  split
  next h =>
    obtain ⟨i,m,g⟩ := h
    exact_mod_cast (show 1 ≤ J.starts e t from
      card_pos.mpr ⟨i,mem_filter.mpr ⟨m,min'_le _ _ g⟩⟩)
  next => positivity

theorem starts_mono (e : β) {t u : ι} (h : t ≤ u) : J.starts e t ≤ J.starts e u := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans h⟩

/-- The rise in an adjacency indicator is bounded by the number of
intervals starting during the time elapsed. -/
theorem rise (e : β) {t u : ι} (h : t ≤ u) :
    J.live e u + (J.starts e t : ℝ) ≤ J.live e t + (J.starts e u : ℝ) := by
  have sm : (J.starts e t : ℝ) ≤ J.starts e u := by exact_mod_cast J.starts_mono e h
  by_cases a : ∃ i ∈ J.tickets e, u ∈ window (J.marks (v e)) i
  · obtain ⟨i,m,l⟩ := a
    rw [J.live_yes m l]
    by_cases q : J.left e i ≤ t
    · have d : t ∈ window (J.marks (v e)) i := between (min'_mem _ _) l q h
      rw [J.live_yes m d]
      exact add_le_add_right sm _
    · have r : 1 + J.starts e t ≤ J.starts e u := by
        rw [add_comm]
        apply card_lt_card
        refine ssubset_iff_of_subset ?_ |>.mpr
          ⟨i,mem_filter.mpr ⟨m,min'_le _ _ l⟩,fun e => q (mem_filter.mp e).2⟩
        intro j hj
        exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.trans h⟩
      exact (show 1 + (J.starts e t : ℝ) ≤ J.starts e u by exact_mod_cast r).trans
        (le_add_of_nonneg_left (J.live_nonneg _ _))
  · rw [show J.live e u = 0 from if_neg a]
    exact add_le_add (J.live_nonneg _ _) sm

end Plans

end
end Voronoi.Menu
