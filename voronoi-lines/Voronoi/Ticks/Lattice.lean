import Voronoi.Ticks.Arithmetic

/-!
# Two shifts work at all the retained scales
-/

namespace Voronoi.Ticks

open Finset
open scoped Classical
noncomputable section

variable {x y z a b : ℝ} {i j k l u v q : ℤ} {m n h : ℕ}
variable {o w C D e r G : ℤ} {B : ℕ}

/-- Index zero here begins at q = 2^40, with q the base-sixteen
logarithm of the aspect ratio rounded down. -/
def unit (n : ℕ) : ℤ := 2^n

theorem unit_pos (n : ℕ) : 0 < unit n := by unfold unit; positivity

theorem unit_dvd (h : n ≤ B) : unit n ∣ unit B :=
  pow_dvd_pow _ h

theorem unit_big (h : n + 100 ≤ B) : 2^100*unit n ≤ unit B := by
  rw [unit,unit,←pow_add]
  exact pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega)

theorem no_three (B : ℕ) : ¬ (3:ℤ) ∣ unit B := by
  have p : Prime (3 : ℤ) := by norm_num
  exact fun g => (by decide : ¬ (3:ℤ) ∣ 2) (p.dvd_of_dvd_pow g)

def period : ℤ := 72057594037927936

theorem positive : 0 < period := by decide

theorem part (h : n + 100 ≤ B) : period*unit n ∣ unit B := by
  rw [show period = 2^56 by decide,unit,unit,←pow_add]
  exact pow_dvd_pow _ (by omega)

theorem single (d : G ∣ i-j) (x : i-j < G) (y : j-i < G) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · have u : G ∣ j-i := by rw [←neg_sub]; exact dvd_neg.mpr d
    exact (y.not_ge (Int.le_of_dvd (sub_pos.mpr l) u)).elim
  · exact l
  exact (x.not_ge (Int.le_of_dvd (sub_pos.mpr l) d)).elim

/-- The excluded interval includes both the fine and coarse levels.
We only need its length to be less than one third of the period. -/
def Clear (n : ℕ) (D o : ℤ) :=
  ∀ j : ℤ, period*(3*unit n) ∣ j-o → j < D-32 ∨ D+384*unit n < j

theorem shifted (D : ℤ) (h : n ≤ B) :
    Clear n D 0 ∨ Clear n D (period*unit B) := by
  by_contra! z
  obtain ⟨u,v⟩ := z
  unfold Clear at u v
  push Not at u v
  obtain ⟨i,l,a,b⟩ := u
  obtain ⟨j,r,c,d⟩ := v
  rw [sub_zero] at l
  have f : period*unit n ∣ period*(3*unit n) := ⟨3,by ring⟩
  have w : period*unit n ∣ j :=
    (dvd_sub_left (mul_dvd_mul_left period (unit_dvd h))).mp (f.trans r)
  have k := unit_pos n
  have same := single (G:=period*unit n) (dvd_sub (f.trans l) w)
    (by unfold period; omega) (by unfold period; omega)
  subst j
  have g : period*(3*unit n) ∣ period*unit B := (dvd_sub_right l).mp r
  have e := (mul_dvd_mul_iff_left positive.ne').mp g
  exact no_three B (dvd_trans (dvd_mul_right ..) e)

end
end Voronoi.Ticks
