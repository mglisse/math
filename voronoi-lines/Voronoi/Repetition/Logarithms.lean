import Voronoi.Repetition.Growth
import Voronoi.Exponent.TreeBudget

/-!
# Converting the two integer scales to natural logarithms
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

open Exponent.Budget

def first : ℝ := 1 + 4/Real.log 2

def second : ℝ := first*(1+Real.log first)+1

theorem first_ge : 1 ≤ first := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  exact le_add_of_nonneg_right (by positivity)

theorem second_pos : 0 < second := by
  have a : 0 < first := zero_lt_one.trans_le first_ge
  have c := Real.log_nonneg first_ge
  unfold second
  positivity

theorem double_bound (pn : 1 ≤ n) :
    ((Nat.log 2 (levels n)+2:ℕ):ℝ) ≤ second * (1+Real.log (1+Real.log (n:ℝ))) := by
  let x := 1+Real.log (n:ℝ)
  have px : 1 ≤ x := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast pn))
  have p : 0 < first := zero_lt_one.trans_le first_ge
  have pos : 0 < x := zero_lt_one.trans_le px
  have u : 0 < (levels n:ℝ) := by exact_mod_cast (levels_pos n : 0 < levels n)
  have g : Real.log (levels n:ℝ) ≤ Real.log first + Real.log x :=
    (Real.log_le_log u (levels_bound pn)).trans_eq (Real.log_mul p.ne' pos.ne')
  have a : Nat.log 2 (levels n)+2 ≤ levels (levels n)+1 :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.le_self_pow (by decide : 4 ≠ 0) _)) 2
  calc
    _ ≤ (levels (levels n):ℝ)+1 := by exact_mod_cast a
    _ ≤ first*(1+Real.log (levels n:ℝ))+1 := by
      exact add_le_add_left (levels_bound (levels_pos n)) _
    _ ≤ second * (1+Real.log x) := by
      have l := Real.log_nonneg px
      have t := Real.log_nonneg first_ge
      unfold second
      nlinarith only [mul_le_mul_of_nonneg_left g p.le,l,mul_nonneg (mul_nonneg p.le t) l]

def constant (C a k : ℕ) := (C:ℝ) * first^a * second^k

theorem constant_pos (p : 0 < X) (a k : ℕ) : 0 < constant X a k := by
  have u := zero_lt_one.trans_le first_ge
  have v := second_pos
  unfold constant
  positivity

theorem convert_count (pn : 1 ≤ n)
    (u : Y ≤ X * (((Nat.log 2 (levels n)+2)^k * (levels n)^d) * m)) :
    (Y:ℝ) ≤ constant X d k * (m:ℝ) * (1+Real.log (n:ℝ))^d *
        (1+Real.log (1+Real.log (n:ℝ)))^k := by
  have p := levels_bound pn
  have q := double_bound pn
  calc
    _ ≤ (X:ℝ) * ((((Nat.log 2 (levels n)+2:ℕ):ℝ)^k * (levels n:ℝ)^d) * (m:ℝ)) :=
      by exact_mod_cast u
    _ ≤ (X:ℝ) * (((second * (1+Real.log (1+Real.log (n:ℝ))))^k *
        (first*(1+Real.log (n:ℝ)))^d) * (m:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg X)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg m)
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) q _)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) p _) (by positivity)
        (pow_nonneg ((Nat.cast_nonneg _).trans q) _)
    _ = _ := by unfold constant; rw [mul_pow,mul_pow]; ring

end
end Voronoi.Repetition
