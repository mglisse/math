import Voronoi.Dash.Clear

/-!
# The new range and the eleven additional comparisons needed per step
-/

namespace Voronoi.Dash

open Finset Fast Compression Chase Sprint
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T U W : Finset α}
variable {P Q : α → α → Prop} {a : Bool} {e f g x y z u v w : α}
variable {c : α → ℕ} {p q : Track α} {Z : Bool → ℕ → α → α}
variable {C : Stamp h}
variable {B : Bool → α → ℕ}
variable {A : Palette H}

def limit (M : ℕ) := 2 * smaller 4 M

theorem limit_formula (M : ℕ) : limit M = 4 * Nat.log 2 M + 50 := by
  unfold limit smaller
  omega

theorem limit_bound : Agreement.Bound 1 limit :=
  (Agreement.Bound.const 2).mul (Compression.shrink 4)

theorem aligned (r : Paths V S W P Z 9) (x : Clear V W P c (k+11) M) :
    Along V S P (record c Z) (2*4) M (k+2) :=
  tracks r x

end
end Voronoi.Dash
