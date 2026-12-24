import Voronoi.Overlay.Pieces

/-!
# Embedding time into one spatial coordinate
-/

namespace Voronoi.Dates

open Finset Exponent Exponent.Count Timeline
open scoped Classical
noncomputable section

variable {α β : Type} [Fintype α] [LinearOrder α]
variable {M : Finset (Finset α)} {H : Finset (α × α)}
variable {r : Finset α → ℕ} {s : Finset α → β}
variable {i j k t u n m b D : ℕ} {A : Annuli (b+1) 3}

def day (i : ℕ) : ℝ := 2^i

theorem pos (i : ℕ) : 0 < day i := by unfold day; positivity

theorem mono : StrictMono day := fun _ _ h => pow_lt_pow_right₀ (by norm_num) h

theorem jump (h : i < j) : 2*day i ≤ day j := by
  have v := mono.monotone (show i+1 ≤ j from h)
  simpa only [day,pow_succ,mul_comm (2:ℝ)] using v

theorem lower (h : 0 < dist (day j) (day i)) :
    day i ≤ 2*dist (day j) (day i) := by
  have e : j ≠ i := fun e => (dist_pos.mp h) (congrArg day e)
  rw [Real.dist_eq]
  rcases e.lt_or_gt with l|u
  · linarith only [jump l,neg_le_abs (day j-day i)]
  linarith only [jump u,le_abs_self (day j-day i),pos i]

theorem right (h : day i < dist (day j) (day i)) : i < j := by
  by_contra! e
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (mono.monotone e))] at h
  linarith only [h,pos j]

end
end Voronoi.Dates
