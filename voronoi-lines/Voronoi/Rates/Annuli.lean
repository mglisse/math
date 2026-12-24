import Voronoi.Rates.Recursion

/-!
# Annuli selected from arbitrary disjoint ranges
-/

namespace Voronoi.Rates

open Finset Tier Towers Ledger
open scoped Classical
noncomputable section

variable {μ : Basis}
variable {a b d k n m i j r h : ℕ} {f g x y z : ℕ → ℕ}
open Agreement (steps)
open Current (rounds)

theorem amount (c : Rate μ (d+1) x) (t : Rate μ (d+1) y) (a : Rate μ d f) :
    Rate μ (d+1) (fun h => Anchors.amount (x h) (y h) (f h)) := by
  have k := (Rate.const 3).add ((t.mul (.const 2)).mul ((Rate.const 4).add c))
  exact ((k.power a).mul (.const 2)).mono fun _ => anchored ..

theorem down (t : Rate μ (d+1) y) (a : Rate μ d f) :
    Rate μ (d+1) (fun h => Breadth.amount (y h) (f h)) :=
  ((((Rate.const 2).add (t.mul (.const 2))).power a).mul (.const 3)).mono fun _ => ordered ..

theorem space (t : Rate μ (d+1) y) (a : Rate μ d f) :
    Rate μ (d+1) (fun h => Orders.Space.need (y h) (f h)) := by
  simp only [space_eq]
  exact amount (.const 0) t a

end
end Voronoi.Rates
