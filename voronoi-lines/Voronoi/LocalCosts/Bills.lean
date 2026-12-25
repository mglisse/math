import Voronoi.LocalCosts.Words

/-!
# Charges for paths
-/

namespace Voronoi.LocalCosts

open Finset Towers Ledger Tier LocalGrid LocalJumps
open scoped Classical
noncomputable section

variable {a b k n d i j m r s h t : ℕ} {f g x y z u v w : ℕ → ℕ}
variable {μ : Basis}

theorem unit (a : Rate μ 0 f) (b : Rate μ 0 g) (p : Room x) (q : Rate μ 1 y) :
    Rate μ 1 (fun h => unitCost (f h) (g h) (x h) (y h)) := by
  have t := price b p
  have u := (a.rise.mul (.const 2)).add (.const 3)
  exact (t.add (t.mul q)).mul (u.add u)

theorem charge (a : Rate μ 0 f) (b : Rate μ 0 g) (p : Room x) :
    Rate μ 1 (fun h => LocalGrid.charge (f h) (g h) (g h) (logStar (x h)+1) (x h) (x h)) :=
  unit a b p ((Rate.const 2).add ((Rate.const 2).mul (short_bill b p)))

theorem per_path (a : Rate μ 0 f) (b : Rate μ 0 g) (p : Room x) :
    Rate μ 1 (fun h => perPath (f h) (g h) (g h) (logStar (x h)+1) (x h) (x h)) :=
  (unit a b p (.const 2)).mul ((Rate.const 1).add (charge a b p))

end
end Voronoi.LocalCosts
