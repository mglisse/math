import Voronoi.Dash.Preserve

/-!
# Compressing a coloring on the selected set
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

def color (H M : ℕ) (A : Palette H) (p : Track α) := addEnds (labels H M A p)

theorem compression (rich : Plentiful V H M A) (l : 4 ≤ H)
    (r : Along V S (earlier c) p (2*H) M (k+2)) (s : Reserve V T U (earlier c))
    (early : Supported V S T (rev (earlier c))) (late : Supported V S T (earlier c))
    (colors : ∀ e ∈ S, paint H M p e = A) :
    Proper V U (color H M A p) k (2*smaller H M) :=
  preserve (both rich l r s early late colors).clear

/-- Nine reserved edges give eight gaps. We use four of the gaps. -/
theorem nine {A : Palette 4} (rich : Plentiful V 4 M A)
    (r : Paths V S W (earlier c) Z 9) (x : Clear V W (earlier c) c (k+11) M)
    (s : Reserve V T U (earlier c))
    (early : Supported V S T (rev (earlier c))) (late : Supported V S T (earlier c))
    (colors : ∀ e ∈ S, paint 4 M (record c Z) e = A) :
    Proper V U (color 4 M A (record c Z)) k (2*smaller 4 M) :=
  compression rich le_rfl (tracks r x) s early late colors

end
end Voronoi.Dash
