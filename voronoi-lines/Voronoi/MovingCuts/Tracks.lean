import Voronoi.MovingCuts.Orders

/-!
# The graph of labels admitting projected tracks
-/

namespace Voronoi.MovingCuts

open Finset Fast Compression Log Log.Cut Log.Cut.Overlap PlaneCuts ChangingRanks
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {h m k r b i j N n : ℕ} {D : Data α ι h}
variable {v w : α → β} {H : ι → ℝ} {e f : α} {S T E : Finset α}
open Alternation (Drawn draw)

open Exponent Exponent.Nearest LiftedSlice

variable [Fintype α] [Fintype ι] {R : ι → Layer v w R3}
variable {G : Gate R3} {A : β → Site R3} {s : β → Bool}

theorem track_bound (supply : Supply n m) (q : Common R G A s H)
    (size : (Fintype.card α)^2 ≤ 2^h) (cap : 2^h ≤ Towers.tower r)
    (big : layers (Bool × Fin n) k r ≤ Fintype.card ι)
    (test : PlaneCuts.Tested R k) :
    Charged univ v w (cost (Bool × Fin n) (Fintype.card ι) k r m) := by
  obtain ⟨D,g,⟨c⟩⟩ := supply q test size
  have pos : 0 < layers (Bool × Fin n) k r := by unfold layers; positivity
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (pos.trans_le big)
  exact orient c cap g (fun _ _ _ _ l r => (R i).simple (Prod.ext l r)) big

end
end Voronoi.MovingCuts
