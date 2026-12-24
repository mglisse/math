import Voronoi.Rates.Height

/-!
# Synchronizing a growing number of coordinates
-/

namespace Voronoi.Rates

open Finset Tier Towers Ledger
open scoped Classical
noncomputable section

variable {μ : Basis}
variable {a b d k n m i j r h : ℕ} {f g x y z : ℕ → ℕ}
open Agreement (steps)
open Current (rounds)

theorem fees (e : Rate μ d (fun h => 2^(rounds h)))
    (k : Rate μ d g) (a : Rate μ d f) :
    Rate μ (d+1) (fun h => Agreement.fees (g h) (rounds h) (f h) h) :=
  (rate e a).power k

theorem sync (e : Rate μ d (fun h => 2^(rounds h)))
    (k : ℕ) (a : Rate μ d f) :
    Rate μ (d+1) (fun h => Agreement.fees k (rounds h) (f h) h) :=
  fees e (.const k) a

end
end Voronoi.Rates
