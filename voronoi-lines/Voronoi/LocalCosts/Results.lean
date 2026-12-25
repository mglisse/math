import Voronoi.LocalCosts.Charges

/-!
# A uniform single exponential per pair
-/

namespace Voronoi.LocalCosts

open Finset Towers Ledger Tier LocalGrid LocalJumps
open scoped Classical
noncomputable section

variable {a b k n d i j m r s h t : ℕ} {f g x y z u v w : ℕ → ℕ}
variable {μ : Basis}

theorem clique_three (a : Rate μ 0 f) (b : Rate μ 0 g) (q : Rate μ 1 y) :
    Rate μ 1 (fun h => cliqueCost (f h) (g h) (logStar (3*h)) (y h) (3*h)) :=
  clique a b ((Room.const 3).mul .var) q

theorem single (a : Rate .height 1 f) :
    ∃ k : ℕ, ∀ h, f h ≤ 2^((logStar h+2)^k) := by
  obtain ⟨k,t⟩ := Tier.zero.mp (Tier.succ.mp a)
  exact ⟨k,fun h => (Repetition.bits_large _).le.trans (power_le (t h))⟩

theorem per_pair (a : Rate .height 0 f) (b : Rate .height 0 g)
    (c : Rate .height 0 x) (q : Rate .height 1 y) :
    ∃ k : ℕ, ∀ h,
      cliqueCost (f h) (Endpoint.Grid.required (g h) (x h)) (logStar (3*h)) (y h) (3*h) ≤
        2^((logStar h+2)^k) :=
  single (clique_three a (Tier.required b c) q)

end
end Voronoi.LocalCosts
