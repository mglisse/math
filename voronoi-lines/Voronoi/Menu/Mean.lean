import Voronoi.Menu.Activity

/-!
# Total storage and pointwise bounds after rounding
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

variable [Fintype β]
variable {w : α → ι → ℝ}

variable [Fintype α]

variable [Fintype κ]

namespace Mix

variable (f : Mix v ask C D)

theorem keep_size : f.keep.card ≤ 2 * C := by
  have r : (f.keep.card : ℝ) ≤ 2 * C := by
    calc
      _ = ∑ _ ∈ f.keep, (1:ℝ) := by simp
      _ ≤ ∑ z ∈ f.keep, 2 * f.support (.inl z) := sum_le_sum fun _ m => (mem_filter.mp m).2
      _ ≤ ∑ z : κ, 2 * f.support (.inl z) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
          mul_nonneg (by norm_num) (f.nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left f.charges (by norm_num)
  exact_mod_cast r

theorem out_size (x : α) (t : ι) : (f.out x t).card ≤ 4 * D := by
  have r : ((f.out x t).card : ℝ) ≤ 4 * D := by
    calc
      _ = ∑ _ ∈ f.out x t, (1:ℝ) := by simp
      _ ≤ ∑ e ∈ f.out x t, 4 * f.live e t := sum_le_sum fun _ m => (mem_filter.mp m).2
      _ ≤ ∑ e ∈ rows v x, 4 * f.live e t :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          mul_nonneg (by norm_num) (f.nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (f.degree _ _) (by norm_num)
  exact_mod_cast r

theorem slots_size (e : β) : ((f.slots e).card : ℝ) ≤ 4 * f.allot e := by
  have b : (f.slots e).card ≤ ⌊4 * f.allot e⌋₊ := by
    have c : (Icc 1 ⌊4 * f.allot e⌋₊).card = ⌊4 * f.allot e⌋₊ := by
      rw [Nat.card_Icc]; omega
    rw [← c]
    apply card_le_card
    intro s hs
    obtain ⟨t,m,rfl⟩ := mem_image.mp hs
    have a := (mem_filter.mp m).2
    unfold hot at a
    refine mem_Icc.mpr ⟨Nat.le_floor ?_, Nat.floor_mono (mul_le_mul_of_nonneg_left
      (f.capped _ _) (by norm_num))⟩
    rw [Nat.cast_one]
    linarith only [a,f.begun e t]
  exact (Nat.cast_le.mpr b).trans (Nat.floor_le (mul_nonneg (by norm_num) (f.positive e)))

theorem volume : weight f.slots ≤ 4 * C := by
  have z : (weight f.slots : ℝ) ≤ 4 * C := by
    rw [weight,Nat.cast_sum]
    refine le_trans (sum_le_sum fun e _ => f.slots_size e) ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left f.supplies (by norm_num)
  exact_mod_cast z

end Mix

end
end Voronoi.Menu
