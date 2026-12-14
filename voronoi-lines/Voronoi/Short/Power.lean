import Voronoi.Exponent.TreeBudget

/-!
# From integer budgets to a real power of the logarithm
-/

namespace Voronoi.Short

open Exponent Budget
noncomputable section

variable {a j n k C v : ℕ} {ε : ℝ}

theorem choose_power (pos : 0 < ε) : ∃ j : ℕ, 1 ≤ j ∧ 1 ≤ ε*j := by
  obtain ⟨j,h⟩ := exists_nat_gt (1/ε)
  have p := (div_lt_iff₀ pos).mp h
  have jp : 0 < (j:ℝ) := (by positivity : 0 < 1/ε).trans h
  exact ⟨j,by exact_mod_cast jp,by rw [mul_comm]; exact p.le⟩

theorem cover_power (pos : 0 < ε) (big : 1 ≤ ε*j) (p : 1 ≤ k) :
    ∃ s : ℕ, 1 ≤ s ∧ k ≤ s^j ∧ (s:ℝ) ≤ 2*(k:ℝ)^ε := by
  have pk : (1:ℝ) ≤ k := by exact_mod_cast p
  let s := ⌈(k:ℝ)^ε⌉₊
  have a : (k:ℝ)^ε ≤ s := Nat.le_ceil _
  have one := Real.one_le_rpow pk pos.le
  refine ⟨s,by exact_mod_cast one.trans a,?_,?_⟩
  · have u := Real.rpow_le_rpow_of_exponent_le pk big
    rw [Real.rpow_one,Real.rpow_mul_natCast (by positivity)] at u
    exact_mod_cast u.trans (pow_le_pow_left₀ (by positivity) a j)
  · exact (Nat.ceil_lt_add_one (zero_le_one.trans one)).le.trans (by linarith only [one])

def pricePower (C a : ℕ) (ε : ℝ) :=
  2*C*(1+4/Real.log 2)^((a:ℝ)+ε)

theorem price_pos (p : 0 < C) (a : ℕ) (ε : ℝ) : 0 < pricePower C a ε := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold pricePower
  positivity

theorem convert_with {P : ℕ} (pn : 1 ≤ n) (pos : 0 < ε) (big : 1 ≤ ε*j)
    (bound : ∀ s : ℕ, 1 ≤ s → levels n ≤ s^j → v ≤ C*s*(levels n)^a*P) :
    (v:ℝ) ≤ pricePower C a ε * (P:ℝ) * (1+Real.log (n:ℝ))^((a:ℝ)+ε) := by
  obtain ⟨s,ps,l,h⟩ := cover_power pos big (levels_pos n)
  have p : (0:ℝ) < levels n := by exact_mod_cast (levels_pos n : 0 < levels n)
  have z : 0 ≤ (a:ℝ)+ε := by positivity
  have u := Real.rpow_le_rpow p.le (levels_bound pn) z
  have t := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have x := Real.log_nonneg (by exact_mod_cast pn : (1:ℝ) ≤ n)
  rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_add p,Real.rpow_natCast] at u
  calc
    _ ≤ (C:ℝ)*s*(levels n:ℝ)^a*(P:ℝ) := by exact_mod_cast bound s ps l
    _ ≤ (C:ℝ)*(2*(levels n:ℝ)^ε)*(levels n:ℝ)^a*(P:ℝ) := by gcongr
    _ = 2*C*(P:ℝ)*((levels n:ℝ)^a*(levels n:ℝ)^ε) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 2*C*(P:ℝ))).trans_eq
      (by unfold pricePower; ring)

theorem convert (pn : 1 ≤ n) (pos : 0 < ε) (big : 1 ≤ ε*j)
    (bound : ∀ s : ℕ, 1 ≤ s → levels n ≤ s^j → v ≤ C*s*(levels n)^a*n^2) :
    (v:ℝ) ≤ pricePower C a ε * (n:ℝ)^2 * (1+Real.log (n:ℝ))^((a:ℝ)+ε) := by
  simpa only [Nat.cast_pow] using convert_with pn pos big bound

end
end Voronoi.Short
