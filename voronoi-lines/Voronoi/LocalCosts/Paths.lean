import Voronoi.LocalCosts.Bills

/-!
# Costs of trees and all rank thresholds
-/

namespace Voronoi.LocalCosts

open Finset Towers Ledger Tier LocalGrid LocalJumps
open scoped Classical
noncomputable section

variable {a b k n d i j m r s h t : ℕ} {f g x y z u v w : ℕ → ℕ}
variable {μ : Basis}

theorem tree (a : Rate μ 0 f) (b : Rate μ 0 g) (p : Room x) :
    Rate μ 1 (fun h => treeCost (f h) (g h) (g h) (logStar (x h)+1) (x h) (x h)) :=
  series ((a.rise.mul (.const 2)).pow 2) (per_path a b p) (a.mul (.const 2))

theorem expense (a : Rate μ 0 f) (b : Rate μ 0 g) (p : Room x) :
    Rate μ 1 (fun h => LocalJumps.expense (f h) (g h) (logStar (x h)+1) (x h) (x h)) := by
  have B := (a.rise.mul (.const 2)).pow 2
  have R := tree a b p
  have W := (Rate.const 4).mul (short_bill b p)
  have length := ((Rate.const 4).mul b).add (.const 1)
  have t := (Rate.const 2).mul (((p.linear μ).add (.const 1)).add (.const 1))
  exact series B (join B W (series B (join B R R) length)) t

end
end Voronoi.LocalCosts
