import Voronoi.Rates.Annuli
import Voronoi.Horizon.Order

/-!
# Passing from observations to separated returns
-/

namespace Voronoi.Rates

open Finset Tier Towers Ledger
open scoped Classical
noncomputable section

variable {μ : Basis}
variable {a b d k n m i j r h : ℕ} {f g x y z : ℕ → ℕ}
open Agreement (steps)
open Current (rounds)

theorem horizon (k : ℕ) (a : Rate μ 0 f) :
    Rate μ 1 (fun h => Horizon.steps k (f h)) :=
  amount (.const 0) (.const k) (a.add (.const 1))

theorem rows (a : Rate μ 0 f) (z : Rate μ 0 g) :
    Rate μ 0 (fun h => 2*(f h+g h)+1) :=
  ((Rate.const 2).mul (a.add z)).add (.const 1)

end
end Voronoi.Rates
