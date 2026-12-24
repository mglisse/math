import Voronoi.Density.Size
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The density exceeds every power of the inverse Ackermann function
-/

namespace Voronoi.Density

open Schedules Towers OrderedTriples
open scoped Classical
noncomputable section

variable {d n m k j r : ℕ}

open Filter

theorem poly (C k : ℕ) : ∀ᶠ i : ℕ in atTop, C * i^k < 2^i := by
  have t := (tendsto_pow_const_div_const_pow_of_one_lt k (r:=2)
    (by norm_num)).const_mul (C:ℝ)
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i h
  change (C:ℝ) * ((i:ℝ)^k / (2:ℝ)^i) < 1 at h
  rw [←mul_div_assoc,div_lt_one (by positivity)] at h
  exact_mod_cast h

theorem controls (n : ℕ) : logStar n ≤ 2 * rounds n + 9 := by
  have h := height_twice (logStar n)
  unfold rounds
  omega

theorem unbounded : Tendsto rounds atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [height_tendsto.eventually (eventually_ge_atTop (2*k+9))] with n h
  have u := controls n
  omega

theorem rate (C k : ℕ) :
    ∀ᶠ n in atTop, C * Lower.inverseAckermann n ^ k < 2^(rounds n) := by
  filter_upwards [unbounded.eventually (poly (C*11^k) k),
    unbounded.eventually (eventually_ge_atTop 1)] with n h p
  have q : Lower.inverseAckermann n ≤ 11 * rounds n := by
    have := inverse_le_height n
    have := controls n
    omega
  apply lt_of_le_of_lt _ h
  rw [mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q _)

end
end Voronoi.Density
