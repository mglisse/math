import Voronoi.LongGaps.Index

/-!
# Expressing both choices directly as gaps in the original paths
-/

namespace Voronoi.LongGaps

open Finset Fast Compression Chase Sprint Dash
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T U W : Finset α}
variable {P Q : α → α → Prop} {a : Bool} {e f g x y z u v w : α}
variable {c : α → ℕ} {p q : Track α} {Z : Bool → ℕ → α → α}
variable {C : Stamp h}

variable {A : Palette H}

/-- One bit fixes the direction on all charts with this palette. -/
def rises (α : Type) (A : Palette H) : Bool := decide (Uphill α H A.2.1)

/-- The index of the first of the two edges in forward order. -/
def index (α : Type) (A : Palette H) (a : Bool) :=
  if rises α A then H + (base A.2.1 a + 1) else H - (base A.2.2 a + 2)

theorem index_lt (α : Type) (A : Palette H) (a : Bool) (l : 4 ≤ H) :
    index α A a < 2*H := by
  have := base_le A.2.1 a
  unfold index
  split <;> omega

theorem flip_span (s : Rules V S P p (2*H) M) (l : i < H)
    (m : e ∈ S) (a : Bool) : span (back H M p) a i e = span p a (H-(i+1)) e := by
  have lo := s.cap m a (H-(i+1)) (by omega)
  have hi := s.cap m a (H-i) (by omega)
  unfold span back
  rw [show H-(i+1)+1 = H-i by omega]
  omega

theorem last_span (p : Track α) (H i : ℕ) (e : α) (a : Bool) :
    span (suffix H p) a i e = span p a (H+i) e := by
  simp [span,suffix,add_assoc]

end
end Voronoi.LongGaps
