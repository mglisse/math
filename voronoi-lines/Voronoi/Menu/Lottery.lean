import Voronoi.Menu.Normalize

/-!
# Expected coverage and storage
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

theorem alive (e i) : f.live e i = ∑ J, f.q J * J.live e i := rfl

theorem charges : ∑ z : κ, f.support (.inl z) ≤ C := by
  unfold support
  rw [sum_comm]
  apply le_trans _ f.stored
  refine sum_le_sum fun J _ => ?_
  have eq : ∑ z : κ, J.score (.inl z) = J.records.card := by
    change ∑ z : κ, J.item z = _
    simp [Plans.item]
  rw [← mul_sum,eq]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right ..)) (f.pos _)

theorem supplies : ∑ e, f.allot e ≤ C := by
  unfold allot
  rw [sum_comm]
  apply le_trans _ f.stored
  refine sum_le_sum fun J _ => ?_
  rw [← mul_sum,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.le_add_left (weight J.tickets) _)) (f.pos _)

theorem degree (x t) : ∑ e ∈ rows v x, f.live e t ≤ D := by
  simp only [alive]
  rw [sum_comm]
  simpa only [Plans.load,mul_sum] using f.crowd x t

theorem begun (e i) : f.live e i ≤ f.start e i := by
  rw [alive]
  exact sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (J.started e i) (f.pos _)

theorem capped (e i) : f.start e i ≤ f.allot e :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) (f.pos _)

theorem positive (e) : 0 ≤ f.allot e :=
  sum_nonneg fun _ _ => mul_nonneg (f.pos _) (Nat.cast_nonneg _)

theorem increasing (e) : Monotone (f.start e) :=
  fun _ _ h => sum_le_sum fun J _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (J.starts_mono e h)) (f.pos _)

theorem rise (e) (a : i ≤ j) :
    f.live e j + f.start e i ≤ f.live e i + f.start e j := by
  rw [alive,alive,start,start,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun J _ => ?_
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (J.rise e a) (f.pos _)

end Mix

end
end Voronoi.Menu
