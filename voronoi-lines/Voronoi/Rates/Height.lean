import Voronoi.Rates.Need

/-!
# Pricing one coordinate of an agreement test
-/

namespace Voronoi.Rates

open Finset Tier Towers Ledger
open scoped Classical
noncomputable section

variable {μ : Basis}
variable {a b d k n m i j r h : ℕ} {f g x y z : ℕ → ℕ}
open Agreement (steps)
open Current (rounds)

theorem column (e : Rate μ d (fun h => 2^(rounds h)))
    (a : Rate μ d f) :
    Rate μ d (fun h => Agreement.cost (rounds h) (2^(Synchrony.height (f h) h))) :=
  (e.base 4).mul ((time a).add (.const 1))

theorem rate (e : Rate μ d (fun h => 2^(rounds h)))
    (a : Rate μ d f) :
    Rate μ (d+1) (fun h => Agreement.rate (rounds h) (f h)
      (Synchrony.height (Agreement.need (rounds h) (f h)) h)) := by
  have t := need e a
  exact (t.rise.power ((power_cost e).mul a)).mul ((column e t).rise.power a)

end
end Voronoi.Rates
