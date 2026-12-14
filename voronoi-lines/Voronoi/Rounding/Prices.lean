import Voronoi.Timeline.Basic

/-!
# Rounding prices to a set of events
-/

namespace Voronoi.Rounding

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {p : ι → ℝ} {w : α → ι → ℝ} {a b k n C D K : ℕ}

/-- The cumulative price strictly before an instant, and up to and
including it. -/
def before (p : ι → ℝ) (i : ι) := ∑ t : ι with t < i, p t
def after (p : ι → ℝ) (i : ι) := ∑ t : ι with t ≤ i, p t

def events (p : ι → ℝ) : Finset ι :=
  univ.filter fun i => ⌊before p i⌋₊ < ⌊after p i⌋₊

theorem before_nonneg (h : ∀ i, 0 ≤ p i) (i : ι) : 0 ≤ before p i :=
  sum_nonneg fun j _ => h j

theorem before_le (h : ∀ i, 0 ≤ p i) {i j : ι} (l : i < j) : after p i ≤ before p j := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => h t)
  exact filter_subset_filter _ (Subset.rfl) |>.trans (fun _ m =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.trans_lt l⟩)

theorem events_size (h : ∀ i, 0 ≤ p i) : ((events p).card : ℝ) ≤ ∑ t, p t := by
  have sm : (events p).card ≤ ⌊∑ t, p t⌋₊ := by
    rw [← card_range ⌊∑ t, p t⌋₊]
    have lt : StrictMonoOn (fun i => ⌊before p i⌋₊) (↑(events p) : Set ι) := by
      exact fun _ a _ _ l => (mem_filter.mp a).2.trans_le (Nat.floor_mono (before_le h l))
    refine card_le_card_of_injOn _ ?_ lt.injOn
    intro i hi
    have le : after p i ≤ ∑ t, p t :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => h t
    exact mem_range.mpr ((mem_filter.mp hi).2.trans_le (Nat.floor_mono le))
  exact (Nat.cast_le.mpr sm).trans (Nat.floor_le (sum_nonneg fun t _ => h t))

theorem no_price (h : ∀ i, 0 ≤ p i) {i j : ι} (l : i ≤ j)
    (none : ∀ x ∈ events p, i ≤ x → x ≤ j → False) :
    after p j < before p i + 1 := by
  suffices z : ⌊after p j⌋₊ ≤ ⌊before p i⌋₊ by
    exact (Nat.lt_floor_add_one (after p j)).trans_le
      (add_le_add_left ((Nat.cast_le.mpr z).trans (Nat.floor_le (before_nonneg h i))) _)
  by_contra! a
  let G := univ.filter fun t => i ≤ t ∧ ⌊before p i⌋₊ < ⌊after p t⌋₊
  obtain ⟨v,hv,m⟩ := exists_min_image G id ⟨j,mem_filter.mpr ⟨mem_univ _,l,a⟩⟩
  have vj : v ≤ j := m j (mem_filter.mpr ⟨mem_univ _,l,a⟩)
  obtain ⟨iv,pv⟩ := (mem_filter.mp hv).2
  refine none v (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt ?_ pv⟩) iv vj
  rcases iv.eq_or_lt with rfl|u
  · exact le_rfl
  obtain ⟨x,hx,max⟩ := exists_max_image (univ.filter (· < v)) id
    ⟨i,mem_filter.mpr ⟨mem_univ _,u⟩⟩
  have ix : i ≤ x := max _ (mem_filter.mpr ⟨mem_univ _,u⟩)
  have eq : univ.filter (· < v) = univ.filter (· ≤ x) := by
    ext t
    exact ⟨fun z => mem_filter.mpr ⟨mem_univ _,max t z⟩,fun z =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp z).2.trans_lt (mem_filter.mp hx).2⟩⟩
  rw [before,eq]
  exact le_of_not_gt fun o => (mem_filter.mp hx).2.not_ge
    (m x (mem_filter.mpr ⟨mem_univ _,ix,o⟩))

end
end Voronoi.Rounding
