import Voronoi.LocalCosts.Cliques

/-!
# Polynomially many stages preserve a single exponential
-/

namespace Voronoi.LocalCosts

open Finset Towers Ledger Tier LocalGrid LocalJumps
open scoped Classical
noncomputable section

variable {a b k n d i j m r s h t : ℕ} {f g x y z u v w : ℕ → ℕ}
variable {μ : Basis}

theorem series (a : Rate μ 1 f) (b : Rate μ 1 g) (c : Rate μ 0 x) :
    Rate μ 1 (fun h => Endpoint.Plot.series (f h) (g h) (x h)) := by
  have t := (((Rate.const 2).mul (Tier.succ.mp b)).add (Tier.succ.mp a)).add (.const 1)
  exact (t.mul (c.add (.const 1))).bits_le fun _ => bit_series ..

theorem join (a : Rate μ 1 f) (b : Rate μ 1 g) (c : Rate μ 1 x) :
    Rate μ 1 (fun h => Endpoint.Plot.joinCost (f h) (g h) (x h)) :=
  b.add (c.mul ((Rate.const 1).add (b.mul a)))

theorem scale (a : Rate μ 0 f) : Rate μ 0 (fun h => Pricing.scale (f h)) :=
  (((Rate.const 2).mul a).add (.const 10)).pow 2

theorem short_bill (a : Rate μ 0 f) (p : Room x) :
    Rate μ 1 (fun h => Recursive.bill (f h) (logStar (x h)+1) (x h+1)) := by
  have t := ((scale a).rise.power a).add ((p.linear μ).add (.const 1)).rise
  refine t.mono fun h => Pricing.rank_bill ?_
  have b : 0 < Pricing.scale (f h) := by unfold Pricing.scale; positivity
  exact (Nat.succ_le_of_lt ((Towers.ceil (x h)).trans_lt (Towers.step _))).trans
    (Nat.le_mul_of_pos_left _ b)

end
end Voronoi.LocalCosts
