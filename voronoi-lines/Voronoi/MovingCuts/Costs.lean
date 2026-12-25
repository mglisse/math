import Voronoi.ChangingRanks.Select

/-!
# Costs for a test on two families of reference intervals
-/

namespace Voronoi.MovingCuts

open Finset Fast Compression Log Log.Cut Log.Cut.Overlap PlaneCuts ChangingRanks
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {h m k r b i j N n : ℕ} {D : Data α ι h}
variable {v w : α → β} {H : ι → ℝ} {e f : α} {S T E : Finset α}
open Alternation (Drawn draw)

def mistakes (k r : ℕ) := 5*(9*(22*r+5)+1)^4*k

def layers (γ : Type) [Fintype γ] (k r : ℕ) := 36 * (36 * (demand γ (mistakes k r) r + 1))

def total (γ : Type) [Fintype γ] (b k r m : ℕ) := expand b (expand b (expense γ b (mistakes k r) r m))

def cost (γ : Type) [Fintype γ] (b k r m : ℕ) := 2 * total γ b k r m

variable [Fintype γ]

theorem sufficient (b : layers γ k r ≤ N) (u : N ≤ 36*i) (v : i ≤ 36*j) :
    demand γ (mistakes k r) r < j := by
  unfold layers at b
  omega

end
end Voronoi.MovingCuts
