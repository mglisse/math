import Voronoi.Rates.Select
import Voronoi.Once.Calendar

/-!
# Counting repetitions on a spatial traversal
-/

namespace Voronoi.Rates

open Finset Tier Towers Ledger
open scoped Classical
noncomputable section

variable {μ : Basis}
variable {a b d k n m i j r h : ℕ} {f g x y z : ℕ → ℕ}
open Agreement (steps)
open Current (rounds)

theorem cells (b : Rate μ 1 f) : Rate μ 2 (fun h => Tickets.cells (f h) h) :=
  (Rate.const 16).mul ((Tier.price b .var).add (.const 1))

theorem load (b : Rate μ 1 f) (a : Rate μ 2 x) :
    Rate μ 2 (fun h => Tickets.load (f h) h (x h)) :=
  (Rate.const 8).mul (((Rate.const 4).mul
    (((Tier.price b .var).add (.const 1)).mul a)).add (.const 4))

theorem toll (b : Rate μ 1 f) :
    Rate μ 2 (fun h => Tickets.toll (f h) h) :=
  (Rate.const 2).mul ((cells b).add (.const 1))

theorem lanes (b : Rate μ 1 f) (k : ℕ) :
    Rate μ 2 (fun h => Lanes.toll (f h) h k) :=
  ((toll b).mul (.const 4)).mul (.const _)

end
end Voronoi.Rates
