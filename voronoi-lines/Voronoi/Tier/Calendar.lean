import Voronoi.Tier.Sum
import Voronoi.Short.Costs

/-!
# Prices for repetitions on a time line
-/

namespace Voronoi.Tier

open Finset Towers Ledger
open scoped Classical
noncomputable section

variable {a b k n d i j m r s h t : ℕ} {f g x y z : ℕ → ℕ}
open Repetition (bits bits_large)
open Agreement (steps)
variable {μ : Basis}

theorem price (a : Rate μ 1 f) (p : Room g) :
    Rate μ 2 (fun h => Short.price (f h) (g h)) := by
  obtain ⟨K,s⟩ := Staircase.log_cost
  have x := p.linear μ
  have y := (((succ.mp a).add x).add (.const 1)).mul (x.add (.const 1))
  refine succ.mpr (succ.mpr (((Rate.const K).mul y).mono fun h => ?_))
  exact s (f h) (g h) (logStar (g h)) ((Towers.ceil _).trans (Nat.le_add_right ..))

instance : Short.Costs (Rate μ 2) where
  constant := Rate.const
  add := Rate.add
  mul := Rate.mul
  repetition b := price (.const b) Room.var

end
end Voronoi.Tier
