import Voronoi.MovingCuts.Steps
import Voronoi.MonotoneSlice.Bounds

/-!
# A uniform estimate for opposite travel directions
-/

namespace Voronoi.MovingCuts

open Finset Fast Compression Log Log.Cut Log.Cut.Overlap PlaneCuts ChangingRanks
open scoped Classical
noncomputable section


open Exponent Exponent.Nearest LiftedSlice

def Bound (n m : ℕ) :=
  ∀ {α β ι : Type} [Fintype α] [Fintype ι] {v w : α → β} {R : ι → Layer v w R3}
    {G : Gate R3} {A : β → Site R3} {s : β → Bool} {H : ι → ℝ} {k h r : ℕ},
      Common R G A s H → (Fintype.card α)^2 ≤ 2^h → 2^h ≤ Towers.tower r →
      layers (Bool × Fin n) k r ≤ Fintype.card ι → PlaneCuts.Tested R k →
      Charged univ v w (cost (Bool × Fin n) (Fintype.card ι) k r m)

theorem uniform : ∃ n m, 1 ≤ n ∧ Bound n m := by
  obtain ⟨n,m,s,q⟩ := PlaneCuts.uniform
  refine ⟨n,m,s,?_⟩
  intro α β ι _ _ v w R G A s H k h r
  exact track_bound q

end
end Voronoi.MovingCuts
