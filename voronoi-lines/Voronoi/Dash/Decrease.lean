import Voronoi.Dash.Increase

/-!
# Endpoint labels for the reversed first half of the tracks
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

def downLabels (h M : ℕ) (p : Track α) (a : Bool) (e : α) := smaller h M - upLabels h p a e

theorem down_lt (l : 4 ≤ h) (d : Frame V S T (rev P) p h M C)
    (r : Against V S P p h M (k+2)) (s : Reserve V T U P)
    (w : Face V U P n a e f) (t : n ≤ k) :
    upLabels h p a f < upLabels h p a e := by
  cases n with
  | zero => exact d.adjacent l (turned (move_mono w.zero s.sub))
  | succ n =>
    obtain ⟨g,b⟩ := s.jump w.right a
    obtain ⟨u,v,z,m,q,j⟩ := s.extra w.left a
    exact d.pack l (s.sub w.right) (s.sub w.left)
      fun _ y o => backward d o y r (w.mono s.sub) (by omega) b m q j

theorem decrease (d : Frame V S T (rev P) p h M C) (l : 4 ≤ h)
    (r : Against V S P p h M (k+2)) (s : Reserve V T U P) :
    Ends V U P (downLabels h M p) k (smaller h M) := by
  refine ⟨fun _ _ _ => Nat.sub_le ..,?_,?_⟩
  · intro e f a m n x
    exact congrArg (smaller h M - ·) (up_equal d l (s.sub m) (s.sub n) x)
  intro e f a n w t
  have v := up_bound d l (s.sub w.left) a
  have u := down_lt l d r s w t
  unfold downLabels
  omega

end
end Voronoi.Dash
