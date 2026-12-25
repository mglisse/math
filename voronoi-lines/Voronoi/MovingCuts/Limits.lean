import Voronoi.MovingCuts.Rates

/-!
# Single exponential density in a polynomial of the tower height
-/

namespace Voronoi.MovingCuts

open Finset Fast Compression Log Log.Cut Log.Cut.Overlap PlaneCuts ChangingRanks
open scoped Classical
noncomputable section


open Tier
open MonotoneSlice (word_rate round_rate)
variable {f g : ℕ → ℕ} (γ : Type) [Fintype γ]

theorem price_rate (m : ℕ) (u : Rate .height 0 f) (p : Rate .height 0 g) :
    Rate .height 1 (fun h => expense γ (f h) (g h) (Current.rounds h) m) := by
  have t := ((u.exp 2).mul (.const (entries γ))).mul (paths m p)
  exact ((u.exp 2).mul (.const _)).mul ((Rate.const 1).add t)

theorem cost_rate (k m : ℕ) (u : Rate .height 0 f) :
    Rate .height 1 (fun h => cost γ (f h) k (Current.rounds h) m) :=
  (Rate.const 2).mul (Current.expand u (Current.expand u (price_rate γ m u (mistakes_rate k))))

theorem estimate :
    ∃ n m, Bound n m ∧ ∀ k, Rate .height 0 (fun h => layers (Bool × Fin n) k (Current.rounds h)) ∧
      ∀ f, Rate .height 0 f → Rate .height 1
        (fun h => cost (Bool × Fin n) (f h) k (Current.rounds h) m) := by
  obtain ⟨n,m,_,d⟩ := uniform
  exact ⟨n,m,d,fun k => ⟨layer_rate _ k,fun _ => cost_rate _ k _⟩⟩

end
end Voronoi.MovingCuts
