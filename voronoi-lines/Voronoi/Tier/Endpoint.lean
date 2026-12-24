import Voronoi.Tier.Payment
import Voronoi.Recursive.Cliques

/-!
# Pricing complete subgraphs at the height of their input
-/

namespace Voronoi.Tier

open Finset Towers Ledger
open scoped Classical
noncomputable section

variable {a b k n d i j m r s h t : ℕ} {f g x y z : ℕ → ℕ}
open Repetition (bits bits_large)
open Agreement (steps)
variable {μ : Basis}

theorem required (a : Rate μ d f) (b : Rate μ d g) :
    Rate μ d (fun h => Endpoint.Grid.required (f h) (g h)) :=
  (b.mul (((a.mul (.const 2)).pow 2).add (.const 1))).add (.const 1)

theorem clique (a : Rate μ 1 f) (b : Rate μ 1 g) (p : Room x) (q : Rate μ 2 y) :
    Rate μ 2 (fun h => Recursive.cliqueCost (f h) (g h) (logStar (x h)) (y h) (x h)) := by
  have t := spatial a b p
  have i := ((Rate.const 4).mul (t.mul q)).add (.const 4)
  have j := (Rate.const 3).mul ((.const 2 : Rate μ 2 _).mul
    (((a.rise.mul (.const 2)).mul (.const 2)).mul ((Rate.const 4).mul i)))
  exact ((Rate.const 16).mul t).mul ((j.add (.const 1)).pow 2)

theorem clique_three (D : ℕ) (b : Rate μ 1 g) (q : Rate μ 2 y) :
    Rate μ 2 (fun h => Recursive.cliqueCost D (g h) (logStar (3*h)) (y h) (3*h)) :=
  clique (.const D) b ((Room.const 3).mul .var) q

end
end Voronoi.Tier
