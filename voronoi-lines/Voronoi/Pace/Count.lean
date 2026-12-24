import Voronoi.Pace.Compare

/-!
# A linear bound on the length of the fast walks to be excluded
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

variable [Fintype ι]

theorem iterated (V : Bool → α → β) (ι : Type) [Fintype ι] (k r M : ℕ) :
    Reduce V ι (size r) k (length r) M (layers k r) (cost (Fintype.card ι) r M) := by
  induction r generalizing M with
  | zero => exact fun _ _ _ l => Fast.count (r:=0) l
  | succ r ih => exact reduce (enough_size r) (enough_layers k r) (ih _)

theorem count (p : Safe V E W D (size r) k (length r) M)
    (many : layers k r < W.card) : ThinAt V E (cost (Fintype.card ι) r M) :=
  iterated V ι k r M E W D p many

end
end Voronoi.Pace
