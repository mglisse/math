import Voronoi.Scopes.Pay
import Voronoi.Exponent.Dyadic
import Voronoi.Precision.Bands

/-!
# Grouping dyadic exponents into nested intervals
-/

namespace Voronoi.Scopes

open Finset Exponent Exponent.Nearest Precision
open scoped Classical
noncomputable section

variable {ι : Type} {m n K : ℕ} {x y : ℝ} {a b : ℤ}

def span (m : ℕ) := (2:ℤ)^m

theorem span_pos (m : ℕ) : 0 < span m := by unfold span; positivity

theorem full (m : ℕ) : (2:ℝ)^span m = ceiling m := by
  rw [span,ceiling,← zpow_natCast]
  simp

/-- Two successive boundaries have ratio 2^(2^m). -/
def bin (m : ℕ) (x : ℝ) := Dyadic.idx x / span m

def base (m : ℕ) (a : ℤ) := (2:ℝ)^(a * span m)

theorem base_pos (m : ℕ) (a : ℤ) : 0 < base m a := by
  unfold base; positivity

theorem base_le (l : a ≤ b) (m : ℕ) : base m a ≤ base m b :=
  zpow_le_zpow_right₀ (by norm_num) (mul_le_mul_of_nonneg_right l (span_pos m).le)

theorem shift (m K : ℕ) (a : ℤ) : base m (a+K) = ceiling m^K * base m a := by
  rw [base,base,add_mul,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),mul_comm (K:ℤ),
    zpow_mul (2:ℝ) (span m),zpow_natCast,full,mul_comm]

theorem lo (m : ℕ) (p : 0 < x) : base m (bin m x) ≤ x :=
  (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Int.ediv_mul_le _ (span_pos m).ne')).trans (Dyadic.lower p)

theorem hi (m : ℕ) (x : ℝ) : x < base m (bin m x+1) :=
  (Dyadic.upper x).trans_le (zpow_le_zpow_right₀ (by norm_num)
    (Int.lt_ediv_add_one_mul_self _ (span_pos m)))

theorem upper (m : ℕ) (x : ℝ) : x ≤ ceiling m * base m (bin m x) := by
  exact (hi m x).le.trans_eq (by simpa only [Nat.cast_one,pow_one] using shift m 1 (bin m x))

theorem close (p : 0 < y) (e : bin m x = bin m y) : x ≤ ceiling m*y := by
  refine (upper m x).trans ?_
  rw [e]
  exact mul_le_mul_of_nonneg_left (lo _ p) (zero_le_one.trans (one_le_ceiling _))

theorem bound (p : 0 < x) (h : x ≤ ceiling m^K * y) :
    bin m x ≤ bin m y + K := by
  have g : x < base m (bin m y + K + 1) := by
    rw [add_right_comm,shift]
    exact h.trans_lt (mul_lt_mul_of_pos_left (hi _ _) (pow_pos
      (zero_lt_one.trans_le (one_le_ceiling _)) _))
  by_contra! e
  exact g.not_ge ((base_le (Int.add_one_le_of_lt e) _).trans (lo _ p))

theorem merge (l : m ≤ n) (x : ℝ) : bin n x = bin m x / span (n-m) := by
  rw [bin,bin,Int.ediv_ediv_of_nonneg (span_pos _).le,span,span,span,← pow_add,
    Nat.add_sub_of_le l]

theorem coarse (l : m ≤ n) (e : bin m x = bin m y) : bin n x = bin n y := by
  rw [merge l x,merge l y,e]

theorem last_mono (l : m ≤ n) (x : ℝ) :
    base m (bin m x+1) ≤ base n (bin n x+1) := by
  rw [merge l x,base,base]
  apply zpow_le_zpow_right₀ (by norm_num)
  have f : span n = span (n-m)*span m := by
    rw [span,span,span,← pow_add,Nat.sub_add_cancel l]
  rw [f,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Int.lt_ediv_add_one_mul_self _ (span_pos _)) (span_pos _).le

end
end Voronoi.Scopes
