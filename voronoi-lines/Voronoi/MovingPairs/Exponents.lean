import Voronoi.MovingPairs.Budget

/-!
# One exponent valid for both the number of layers and the density
-/

namespace Voronoi.MovingPairs

open Finset LinearSlice Exponent Nearest LiftedSlice Log.Wall Reach Exponent.Count Short
open scoped Classical
noncomputable section

open Tier Towers

variable {f g : ℕ → ℕ} {n₀ m₀ n m d b : ℕ}

def power (C N : ℕ) := (logStar N+2)^C

theorem together (u : Rate .height 0 f) (p : Rate .height 1 g) :
    ∃ C : ℕ, ∀ N, f N ≤ power C N ∧ g N ≤ 2^power C N := by
  obtain ⟨C,h⟩ := zero.mp (u.add (Tier.succ.mp p))
  refine ⟨C,fun N => ?_⟩
  have t : f N + Repetition.bits (g N) ≤ power C N := h N
  exact ⟨(Nat.le_add_right ..).trans t,
    (Repetition.bits_large _).le.trans (power_le ((Nat.le_add_left ..).trans t))⟩

theorem exponents (n₀ m₀ n m d : ℕ) :
    ∃ C : ℕ, ∀ N, steps n₀ n m N ≤ power C N ∧ penalty n₀ m₀ n m d N ≤ 2^power C N :=
  together (steps_rate n₀ n m) (penalty_rate n₀ m₀ n m d)

end
end Voronoi.MovingPairs
