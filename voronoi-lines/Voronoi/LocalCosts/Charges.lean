import Voronoi.LocalCosts.Paths

/-!
# The factor per pair
-/

namespace Voronoi.LocalCosts

open Finset Towers Ledger Tier LocalGrid LocalJumps
open scoped Classical
noncomputable section

variable {a b k n d i j m r s h t : ℕ} {f g x y z u v w : ℕ → ℕ}
variable {μ : Basis}

theorem factor (a : Rate μ 0 f) (b : Rate μ 0 g) (p : Room x) :
    Rate μ 1 (fun h => LocalJumps.factor (f h) (g h) (logStar (x h)+1) (x h) (x h)) :=
  (Rate.const 1).add ((expense a b p).mul ((a.rise.mul (.const 2)).pow 2))

theorem clique (a : Rate μ 0 f) (b : Rate μ 0 g) (p : Room x) (q : Rate μ 1 y) :
    Rate μ 1 (fun h => cliqueCost (f h) (g h) (logStar (x h)) (y h) (x h)) := by
  have t := factor a b p
  have i := ((Rate.const 4).mul (t.mul q)).add (.const 4)
  have j := (Rate.const 3).mul ((.const 2 : Rate μ 1 _).mul
    (((a.rise.mul (.const 2)).mul (.const 2)).mul ((Rate.const 4).mul i)))
  exact ((Rate.const 16).mul t).mul ((j.add (.const 1)).pow 2)

end
end Voronoi.LocalCosts
