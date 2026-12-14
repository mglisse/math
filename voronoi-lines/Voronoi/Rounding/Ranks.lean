import Voronoi.Rounding.Flow

/-!
# Grouping occurrences by the cumulative starting mass
-/

namespace Voronoi.Rounding

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {φ : α → ι → ι}
variable {p : ι → ℝ} {w : α → ι → ℝ} {a b k n C D K : ℕ}

namespace Flow

variable (f : Flow B C D φ) {x y : α} {s t : ι}

def tick (x y : α) (t : ι) := ⌊4 * f.starts x y t⌋₊

def first (x y : α) (t : ι) :=
  (univ.filter fun s => f.tick x y s = f.tick x y t).min'
    ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem first_le (x y : α) (t : ι) : f.first x y t ≤ t :=
  by unfold first; apply min'_le; exact mem_filter.mpr ⟨mem_univ _,rfl⟩

theorem first_tick (x y : α) (t : ι) :
    f.tick x y (f.first x y t) = f.tick x y t :=
  by
    have m : f.first x y t ∈ univ.filter (fun u => f.tick x y u = f.tick x y t) :=
      min'_mem _ _
    exact (mem_filter.mp m).2

theorem first_eq (e : f.tick x y s = f.tick x y t) : f.first x y s = f.first x y t := by
  apply le_antisymm
  · unfold first
    apply min'_le
    exact (mem_filter.mpr ⟨mem_univ _,(f.first_tick _ _ t).trans e.symm⟩)
  · unfold first
    apply min'_le
    exact (mem_filter.mpr ⟨mem_univ _,(f.first_tick _ _ s).trans e⟩)

/-- Between the start of this group and a time of strong demand,
the adjacency has at least a quarter unit of weight. -/
theorem warm (a : 1 ≤ 2 * f.live x y t) (l : f.first x y t ≤ s) (r : s ≤ t) :
    1 ≤ 4 * f.live x y s := by
  have g : (f.tick x y t : ℝ) ≤ 4 * f.starts x y s := by
    rw [← f.first_tick x y t]
    exact (Nat.floor_le (mul_nonneg (by norm_num)
      ((f.nonneg x y _).trans (f.begun x y _)))).trans
      (mul_le_mul_of_nonneg_left (f.increasing x y l) (by norm_num))
  have b : 4 * f.starts x y t < (f.tick x y t : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith only [a,g,b,f.rise x y r]

def out (s : ι) (x : α) := univ.filter fun y => 1 ≤ 4 * f.live x y s

omit [Fintype ι] in
theorem out_size (s : ι) (x : α) : (f.out s x).card ≤ 4 * D := by
  have r : ((f.out s x).card : ℝ) ≤ 4 * D := by
    calc
      _ = ∑ _y ∈ f.out s x, (1:ℝ) := by simp
      _ ≤ ∑ y ∈ f.out s x, 4 * f.live x y s := sum_le_sum fun _ m => (mem_filter.mp m).2
      _ ≤ ∑ y, 4 * f.live x y s := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun y _ _ => mul_nonneg (by norm_num) (f.nonneg _ _ _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (f.degree _ _) (by norm_num)
  exact_mod_cast r

def slots (x y : α) :=
  (univ.filter fun t => 1 ≤ 2 * f.live x y t).image (f.first x y)

theorem slots_size (x y : α) : ((f.slots x y).card : ℝ) ≤ 4 * f.amount x y := by
  have b : (f.slots x y).card ≤ ⌊4 * f.amount x y⌋₊ := by
    have c : (Icc 1 ⌊4 * f.amount x y⌋₊).card = ⌊4 * f.amount x y⌋₊ := by
      rw [Nat.card_Icc]; omega
    rw [← c]
    refine card_le_card_of_injOn (f.tick x y) ?_ ?_
    · intro s hs
      obtain ⟨t,m,rfl⟩ := mem_image.mp hs
      rw [Finset.mem_coe,mem_Icc,f.first_tick]
      have a := (mem_filter.mp m).2
      refine ⟨Nat.le_floor ?_, Nat.floor_mono (mul_le_mul_of_nonneg_left
        (f.capped _ _ _) (by norm_num))⟩
      rw [Nat.cast_one]
      linarith only [a,f.begun x y t]
    · intro s hs t ht e
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      rw [f.first_tick,f.first_tick] at e
      exact f.first_eq e
  exact (Nat.cast_le.mpr b).trans (Nat.floor_le (mul_nonneg (by norm_num) (f.positive _ _)))

end Flow

end
end Voronoi.Rounding
