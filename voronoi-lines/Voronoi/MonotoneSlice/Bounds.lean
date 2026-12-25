import Voronoi.MonotoneSlice.Growth

/-!
# One exponential in a polynomial of the tower height for common travel
-/

namespace Voronoi.MonotoneSlice

open Finset Fast Compression Log Log.Cut Log.Cut.Overlap Reach Interleave OrderedLayers
open scoped Classical
noncomputable section


open Tier Towers

variable {μ : Tier.Basis} {f g x : ℕ → ℕ} {k d n : ℕ}

theorem amount_rate (μ : Tier.Basis) (k : ℕ) :
    Rate μ 1 (fun h => amount k (Current.rounds h)) := by
  have t := ((Rate.const 4).mul (budget_rate μ k)).add (.const 1)
  exact word_rate t (round_rate μ) (((Rate.const 2).mul t).add (.const 1))

theorem fee_rate (k : ℕ) (p : Rate μ 0 f) :
    Rate μ 1 (fun h => fee (f h) k (Current.rounds h)) := by
  have t : Rate μ 1 (fun h => bill (f h) k (Current.rounds h)) :=
    ((p.exp 2).mul (.const _)).mul (amount_rate μ k)
  have w := (Rate.const 2).mul (Current.expand p (Current.expand p t))
  exact w.add w

open Exposure.Flow.StraightSlice

theorem steps (d n : ℕ) :
    Rate .height 0 (fun h => horizontal d n (Current.rounds h)) :=
  ((Rate.const _).mul (need_rate .height _)).add (.const 1)

theorem parallel (d n : ℕ) (p : Rate .height 0 f) :
    Rate .height 1 (fun h => orderCost d n (Current.rounds h) (f h)) :=
  (p.exp _).mul (fee_rate _ ((need_rate .height _).add (.const 1)))

end
end Voronoi.MonotoneSlice
