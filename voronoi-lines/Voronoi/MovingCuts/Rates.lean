import Voronoi.MovingCuts.Uniform

/-!
# Charging the comparison words at polynomially many layers
-/

namespace Voronoi.MovingCuts

open Finset Fast Compression Log Log.Cut Log.Cut.Overlap PlaneCuts ChangingRanks
open scoped Classical
noncomputable section


open Tier
open MonotoneSlice (word_rate round_rate)
variable {f g : ℕ → ℕ} (γ : Type) [Fintype γ]

theorem rounds (p : Rate .height 0 g) :
    Rate .height 0 (fun h => OrderedLayers.rounds (g h) (Current.rounds h)) :=
  ((Rate.const 4).mul (MonotoneSlice.layer_rate p (round_rate .height))).add (.const 1)

theorem signs (m : ℕ) (u : Rate .height 0 f) :
    Rate .height 0 (fun h => SignWords.count (f h) m) := by
  have t := u.add (.const 1)
  exact (((t.mul t).mul (.const 4)).pow m).mul (.const 2)

theorem paths (m : ℕ) (p : Rate .height 0 g) :
    Rate .height 1 (fun h => SignWords.expense (g h) (Current.rounds h) m) :=
  word_rate (rounds p) (round_rate .height) (signs m (rounds p))

theorem mistakes_rate (k : ℕ) :
    Rate .height 0 (fun h => mistakes k (Current.rounds h)) := by
  have t := ((Rate.const 22).mul (round_rate .height)).add (.const 5)
  exact ((Rate.const 5).mul ((((Rate.const 9).mul t).add (.const 1)).pow 4)).mul (.const k)

theorem layer_rate (k : ℕ) :
    Rate .height 0 (fun h => layers γ k (Current.rounds h)) := by
  have a := mistakes_rate k
  have t := (Rate.const (entries γ)).mul
    ((Rate.const 4).mul (MonotoneSlice.layer_rate a (round_rate .height)))
  have d := ((Rate.const (Fintype.card Shape)).mul (t.add a)).add a
  exact (Rate.const 36).mul ((Rate.const 36).mul (d.add (.const 1)))

end
end Voronoi.MovingCuts
