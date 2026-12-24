import Voronoi.Dash.Decrease

/-!
# One choice of endpoints for all subsets and all layers of one class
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

def labels (H M : ℕ) (A : Palette H) (p : Track α) :=
  if Uphill α H A.2.1 then upLabels H (suffix H p)
  else downLabels H M (back H M p)

theorem both (rich : Plentiful V H M A) (l : 4 ≤ H)
    (r : Along V S P p (2*H) M (k+2)) (s : Reserve V T U P)
    (early : Supported V S T (rev P)) (late : Supported V S T P)
    (colors : ∀ e ∈ S, paint H M p e = A) :
    Ends V U P (labels H M A p) k (smaller H M) := by
  unfold labels
  split
  next y =>
    exact increase ⟨rich.last,y,r.localRules.suffix,
      fun e m => congrArg (fun w : Palette H => w.2.1) (colors e m),late⟩ l r.suffix s
  next y =>
    have u := (half rich (by omega)).resolve_left y
    exact decrease ⟨rich.first,u,r.localRules.back,
      fun e m => congrArg (fun w : Palette H => w.2.2) (colors e m),early⟩ l r.back s

end
end Voronoi.Dash
