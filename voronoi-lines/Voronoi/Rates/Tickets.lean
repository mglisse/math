import Voronoi.Rates.Costs

/-!
# The two prices for a prescribed number of returns
-/

namespace Voronoi.Rates

open Finset Tier Towers Ledger
open scoped Classical
noncomputable section

variable {μ : Basis}
variable {a b d k n m i j r h : ℕ} {f g x y z : ℕ → ℕ}
open Agreement (steps)
open Current (rounds)

theorem expense (b : Rate μ 1 f) (a : Rate μ 2 x) :
    Rate μ 2 (fun h => Depot.expense (f h) h (x h)) :=
  (toll b).add (load b a)

theorem ticket (b : Rate μ 1 f) (k : ℕ) (a : Rate μ 2 x) :
    Rate μ 2 (fun h => Double.ticket (f h) k h (x h)) := by
  have t := ((Rate.const 2).mul b).add (.const 2)
  exact (lanes t k).add (load t a)

end
end Voronoi.Rates
