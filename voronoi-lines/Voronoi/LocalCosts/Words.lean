import Voronoi.LocalCosts.Branches

/-!
# The price of the two rank words
-/

namespace Voronoi.LocalCosts

open Finset Towers Ledger Tier LocalGrid LocalJumps
open scoped Classical
noncomputable section

variable {a b k n d i j m r s h t : ℕ} {f g x y z u v w : ℕ → ℕ}
variable {μ : Basis}

theorem need (a : Rate μ 0 f) : Rate μ 1 (fun h => TwinPaths.need (f h)) := by
  refine ((Rate.const 3).mul ((a.add (.const 4)).rise.power a)).mono fun h => ?_
  exact (Nat.le_add_right ..).trans (TwinPaths.bound _)

theorem multiplier (a : Rate μ 0 f) (b : Rate μ 0 g) :
    Rate μ 1 (fun h => LocalWindows.multiplier (f h) (g h)) := by
  have n := (need a).power ((b.add b).add (.const 1))
  have p := ((Rate.const 2).mul (a.exp 3)).mul (((scale a).rise.power a).add b.rise)
  exact n.mul ((Rate.const 1).add ((Rate.const 8).mul p))

theorem price (a : Rate μ 0 f) (p : Room x) :
    Rate μ 1 (fun h => LocalGrid.price (f h) (x h)) :=
  multiplier (a.mono (g:=fun h => f h - 1) fun _ => Nat.sub_le ..)
    (((Room.const 4).mul p.exp).linear μ)

end
end Voronoi.LocalCosts
