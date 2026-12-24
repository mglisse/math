import Voronoi.Pace.Terms

/-!
# Room for the two stars at every reduction
-/

namespace Voronoi.Pace

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {N B A : ℕ} {U W : Finset ι}
variable {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {Z : Bool → ℕ → α → α} {L R : Bool → α → α}
variable {Q : ι → Finset α → Prop}
variable {Y : ι → Track α} {G : Palette 4}

theorem enough_size (r : ℕ) : 396 ≤ size r := by
  induction r with
  | zero => decide
  | succ r ih => exact ih.trans (size_le _)

theorem enough_layers (k r : ℕ) : k ≤ layers k r := by
  induction r with
  | zero => exact enough k 1
  | succ r ih => exact ih.trans (need_le _)

theorem fits (r : ℕ) : 2 ≤ size r := (by decide : 2 ≤ 396).trans (enough_size r)

end
end Voronoi.Pace
