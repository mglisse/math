import Voronoi.MonotoneSlice.Vertical
import Voronoi.Current.Rounds

/-!
# Uniform costs for variable words and layers
-/

namespace Voronoi.MonotoneSlice

open Finset Fast Compression Log Log.Cut Log.Cut.Overlap Reach Interleave OrderedLayers
open scoped Classical
noncomputable section


open Tier Towers

variable {μ : Tier.Basis} {f g x : ℕ → ℕ} {k d n : ℕ}

theorem round_rate (μ : Tier.Basis) : Rate μ 0 Current.rounds :=
  (Tier.height μ).add (.const 2)

theorem tower_cap (h : ℕ) : 2^h ≤ tower (Current.rounds h) := by
  rw [Current.rounds,Towers.rise]
  exact power_le ((Towers.ceil _).trans (Towers.step _).le)

theorem layer_rate (u : Rate μ 0 f) (p : Rate μ 0 g) :
    Rate μ 0 (fun h => FixedOrder.layers (f h) (g h)) := by
  simp only [FixedOrder.layers,FixedOrder.formula,FixedOrder.depth]
  have x := ((Rate.const 11).mul p).add (.const 2)
  have y := ((Rate.const 24).mul (((p.add (.const 1)).mul (.const 916)).add (.const 4))).add (.const 4)
  exact (x.mul y).mul u

theorem word_rate (u : Rate μ 0 f) (p : Rate μ 0 g) (w : Rate μ 0 x) :
    Rate μ 1 (fun h => OrderedLayers.cost (f h) (g h) (x h)) := by
  have t := (((Rate.const 2).mul u).add ((p.add (.const 1)).mul (.const 916))).add (.const 7)
  exact ((Rate.const 1).add (t.mul w)).exp 2

theorem budget_rate (μ : Tier.Basis) (k : ℕ) :
    Rate μ 0 (fun h => budget k (Current.rounds h)) := by
  have p := round_rate μ
  have z := (Rate.const 3).mul (((Rate.const 22).mul p).add (.const 5))
  exact layer_rate (z.mul (z.mul (.const k))) p

theorem need_rate (μ : Tier.Basis) (k : ℕ) :
    Rate μ 0 (fun h => MonotoneSlice.need k (Current.rounds h)) :=
  (Rate.const _).mul (((Rate.const 2).mul ((Rate.const 4).mul (budget_rate μ k))).add (.const 1))

end
end Voronoi.MonotoneSlice
