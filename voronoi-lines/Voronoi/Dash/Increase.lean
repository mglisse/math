import Voronoi.Dash.Ends

/-!
# Endpoint labels when using the last half of the tracks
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

def upLabels (h : ℕ) (p : Track α) (a : Bool) (e : α) := filled h p a 0 e

theorem up_bound (d : Frame V S T Q p h M C) (l : 4 ≤ h)
    (m : e ∈ T) (a : Bool) : upLabels h p a e ≤ smaller h M :=
  cap d.rules (d.support.1 m) (by omega) a

theorem up_equal (d : Frame V S T Q p h M C) (l : 4 ≤ h)
    (m : e ∈ T) (n : f ∈ T) (eq : V a e = V a f) :
    upLabels h p a e = upLabels h p a f :=
  same d.rules d.stamps (d.support.1 m) (d.support.1 n) eq (by omega)

theorem increase (d : Frame V S T P p h M C) (l : 4 ≤ h)
    (r : Along V S P p h M (k+2)) (s : Reserve V T U P) :
    Ends V U P (upLabels h p) k (smaller h M) := by
  refine ⟨fun _ m => up_bound d l (s.sub m),
    fun _ _ _ m n => up_equal d l (s.sub m) (s.sub n),?_⟩
  intro e f a n w t
  cases n with
  | zero => exact d.adjacent l (move_mono w.zero s.sub)
  | succ n =>
    obtain ⟨g,b⟩ := s.jump w.right a
    exact d.pack l (s.sub w.left) (s.sub w.right)
      fun _ y o => forward d o y r (w.mono s.sub) (by omega) b

end
end Voronoi.Dash
