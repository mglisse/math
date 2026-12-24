import Voronoi.Menu.Plan

/-!
# A ticket pays at most one except at a price event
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

theorem window_cost {p : ι → ℝ} (h : ∀ i, 0 ≤ p i) (i : ι) :
    ∑ t ∈ window (events p) i, p t ≤ 1 + if i ∈ events p then p i else 0 := by
  by_cases a : i ∈ events p
  · have e : window (events p) i = {i} := by
      exact eq_singleton_iff_unique_mem.mpr ⟨center _ _,fun _ m => (at_price a m).symm⟩
    rw [e,sum_singleton,if_pos a]
    linarith
  rw [if_neg a]
  let W := window (events p) i
  have ne : W.Nonempty := ⟨i,center _ _⟩
  let t := W.min' ne
  let u := W.max' ne
  have mt : t ∈ W := min'_mem _ _
  have mu : u ∈ W := max'_mem _ _
  have z := no_price h (le_max' W t mt) (clear_range a mt mu)
  have bd : before p t + ∑ j ∈ W, p j ≤ after p u := by
    have d : Disjoint (univ.filter (· < t)) W :=
      disjoint_left.mpr fun x hx m => (mem_filter.mp hx).2.not_ge (min'_le _ _ m)
    have sub : (univ.filter (· < t)) ∪ W ⊆ univ.filter (· ≤ u) := by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hj with b|b
      · exact le_trans (mem_filter.mp b).2.le (le_max' W t mt)
      · exact le_max' W j b
    rw [before,← sum_union d]
    exact sum_le_sum_of_subset_of_nonneg sub fun j _ _ => h j
  change ∑ j ∈ W, p j ≤ _
  change after p u < _ at z
  linarith only [bd,z]

namespace Plans

theorem pay_tickets {w : α → ι → ℝ} (J : Plans v ask) (pos : ∀ x t, 0 ≤ w x t)
    (pr : J.marks = fun x => events (w x)) (e : β) :
    ∑ t, w (v e) t * J.live e t ≤
      ((J.tickets e).card : ℝ) + ∑ i ∈ J.tickets e, (if i ∈ events (w (v e)) then w (v e) i else 0) := by
  calc
    _ ≤ ∑ t, ∑ i ∈ J.tickets e,
        if t ∈ window (J.marks (v e)) i then w (v e) t else 0 := by
      refine sum_le_sum fun t _ => ?_
      unfold live Seen
      have g (i) (_ : i ∈ J.tickets e) : (0:ℝ) ≤
          if t ∈ window (J.marks (v e)) i then w (v e) t else 0 := by
        split <;> first | exact pos _ _ | exact le_rfl
      split
      next h =>
        obtain ⟨i,m,l⟩ := h
        have v := single_le_sum g m
        rw [if_pos l] at v
        rw [mul_one]
        exact v
      next => rw [mul_zero]; exact sum_nonneg g
    _ = ∑ i ∈ J.tickets e, ∑ t ∈ window (events (w (v e))) i, w (v e) t := by
      rw [sum_comm,pr]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter]
      simp
    _ ≤ ∑ i ∈ J.tickets e, (1 + (if i ∈ events (w (v e)) then w (v e) i else 0)) :=
      sum_le_sum fun _ _ => window_cost (pos _) _
    _ = _ := by simp [sum_add_distrib]

end Plans

end
end Voronoi.Menu
