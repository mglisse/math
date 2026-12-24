import Voronoi.Inspections.Rule
import Voronoi.Density.Round

/-!
# Independent choices of the degree and the number of visits
-/

namespace Voronoi.Inspections

open Finset Schedules
open scoped Classical
noncomputable section

variable {A F X Y : Type} {m i j n t B M r d s : ℕ}
variable {p : Plan A F m} {u v w : A × F}

theorem obstruction (pd : 0 < d) (r : ℕ) (h : n+2 ≤ 2^r) (low : growth d r * 2^r ≤ M)
    (l : Rule n M B) : d ≤ 2*B := by
  letI : NeZero d := ⟨pd.ne'⟩
  obtain ⟨F,_,p,e,c⟩ := timed (Fin d) r
  rw [Fintype.card_fin] at e
  have pos := (Density.growth_pos pd r).trans_eq e.symm
  have b (v i) := (c v i).trans ((Nat.mul_le_mul_right _ e.le).trans low)
  simpa only [Fintype.card_fin] using needed p pos h b l

open Towers

theorem fits (q r : ℕ) (a : r ≤ q+1)
    (limit : logStar q + 3 + r ≤ s) : growth (2^q) r * 2^r ≤ tower s := by
  have g : 2 * 2^q * 2^q = (2:ℕ)^(2*q+1) := by
    rw [mul_assoc,←pow_add,Nat.pow_succ',two_mul q]
  have z := Density.scaled_height (2^q) r
  rw [g] at z
  have t := (z.trans (Nat.add_le_add_right (height_scale _) _)).trans limit
  have b : 2^r ≤ 2 * 2^q := by rw [← Nat.pow_succ']; exact power_le a
  rw [mul_comm]
  exact ((Nat.mul_le_mul_right _ b).trans (ceil _)).trans (strict.monotone t)

/-- This version uses a power of two as the degree. -/
theorem dyadic (q r : ℕ) (h : n+2 ≤ 2^r) (a : r ≤ q+1)
    (limit : logStar q + 3 + r ≤ s) (l : Rule n (tower s) B) : 2^q ≤ 2*B := by
  exact obstruction (Nat.pow_pos (by decide)) r h (fits q r a limit) l

end
end Voronoi.Inspections
