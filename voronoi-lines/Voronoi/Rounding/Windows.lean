import Voronoi.Rounding.Prices

/-!
# An interval at a selected occurrence
-/

namespace Voronoi.Rounding

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {p : ι → ℝ} {w : α → ι → ℝ} {a b k n C D K : ℕ}

variable {S : Finset ι} {i j t u : ι}

/-- Include the selected occurrence even if it is itself a price event.
In this case its interval is a singleton. -/
def window (S : Finset ι) (i : ι) : Finset ι :=
  univ.filter fun t => i = t ∨ ∀ j ∈ S, min i t ≤ j → j ≤ max i t → False

theorem mem_window : t ∈ window S i ↔ i = t ∨
    ∀ j ∈ S, min i t ≤ j → j ≤ max i t → False :=
  mem_filter.trans (and_iff_right (mem_univ t))

theorem center (S : Finset ι) (i : ι) : i ∈ window S i :=
  mem_window.mpr (.inl rfl)

theorem clean (h : i ∉ S) (m : t ∈ window S i) :
    ∀ j ∈ S, min i t ≤ j → j ≤ max i t → False := by
  rcases mem_window.mp m with rfl|a
  · intro j hj l r
    have := le_antisymm (by simpa using l : i ≤ j) (by simpa using r : j ≤ i)
    exact h (this ▸ hj)
  · exact a

theorem clear_range (h : i ∉ S) (x : t ∈ window S i) (y : u ∈ window S i) :
    ∀ j ∈ S, t ≤ j → j ≤ u → False := by
  intro j hj l r
  rcases le_total i j with q|q
  · exact clean h y _ hj (le_trans (min_le_left _ _) q) (le_trans r (le_max_right _ _))
  · exact clean h x _ hj (le_trans (min_le_right _ _) l) (le_trans q (le_max_left _ _))

theorem at_price (h : i ∈ S) (x : t ∈ window S i) : i = t :=
  (mem_window.mp x).resolve_right fun a => a _ h (min_le_left _ _) (le_max_left _ _)

theorem between (x : t ∈ window S i) (y : u ∈ window S i) (l : t ≤ j) (r : j ≤ u) :
    j ∈ window S i := by
  by_cases a : i ∈ S
  · have e := at_price a x
    exact mem_window.mpr (.inl (le_antisymm (e.trans_le l) (r.trans_eq (at_price a y).symm)))
  apply mem_window.mpr
  right
  intro v hv m n
  rcases le_total i v with q|q
  · exact clean a y _ hv ((min_le_left _ _).trans q) (n.trans (max_le_max_left _ r))
  · exact clean a x _ hv ((min_le_min_left _ l).trans m) (q.trans (le_max_left _ _))

theorem cost (h : ∀ i, 0 ≤ p i) (i : ι) :
    ∑ t ∈ window (events p) i, p t ≤ 1 + p i := by
  by_cases a : i ∈ events p
  · have e : window (events p) i = {i} := by
      exact eq_singleton_iff_unique_mem.mpr ⟨center _ _,fun _ m => (at_price a m).symm⟩
    rw [e,sum_singleton]
    linarith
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
  linarith only [h i,bd,z]

end
end Voronoi.Rounding
