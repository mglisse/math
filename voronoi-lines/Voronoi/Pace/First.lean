import Voronoi.Pace.Last

/-!
# Introducing the nine initial observations at a vertex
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

def larger (N : ℕ) := tests (6*tests N 3) 9
def need (B : ℕ) := budget (amount B) 9
def fee (b A : ℕ) := price b (last b A) 9

variable [Fintype ι]

theorem reduce (room : 396 ≤ N) (big : k ≤ B) (done : Reduce V ι N k h (limit M) B A) :
    Reduce V ι (larger N) k (h+11) M (need B) (fee (Fintype.card ι) A) := by
  intro E W D v many
  refine select (wins D) (n:=9) (B:=amount B) (N:=6*tests N 3)
    (Q:=fun i S => Proper V S (D i) (h+11) M) v many ?_
  intro F U Z' l m
  exact groups (inspect l) m room big done

end
end Voronoi.Pace
