import Voronoi.Tier.Calendar
import Voronoi.Pricing.Total

/-!
# Paying for a family of endpoint tests
-/

namespace Voronoi.Tier

open Finset Towers Ledger
open scoped Classical
noncomputable section

variable {a b k n d i j m r s h t : ℕ} {f g x y z : ℕ → ℕ}
open Repetition (bits bits_large)
open Agreement (steps)
variable {μ : Basis}

theorem factor (a : Rate μ 1 f) (b : Rate μ 1 g) (p : Rate μ 1 (fun h => 2^(x h))) (q : Room z)
    (u : ∀ h, y h ≤ tower (x h)) (v : ∀ h, 2^(z h) ≤ tower (x h)) :
    Rate μ 2 (fun h => Recursive.factor (f h) (g h) (x h) (y h) (z h)) := by
  obtain ⟨K,s⟩ := Pricing.one_step
  have t := (((a.add b).add p).add (.const 2)).pow K
  exact (t.mul ((succ.mp (price b q)).add (.const 1))).bits_le
    fun h => s _ _ _ _ _ (u h) (v h)

theorem spatial (a : Rate μ 1 f) (b : Rate μ 1 g) (p : Room x) :
    Rate μ 2 (fun h => Recursive.factor (f h) (g h) (logStar (x h)+1) (x h) (x h)) := by
  apply factor a b _ p
  · intro h
    exact (Towers.ceil _).trans (step _).le
  · intro h
    rw [Towers.rise]
    exact power_le (Towers.ceil _)
  · simp only [pow_succ]
    exact ((p.linear μ).exp 2).mul (.const 2)

end
end Voronoi.Tier
