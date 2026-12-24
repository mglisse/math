import Voronoi.Compression.Rules

/-!
# Restricting to the second half or reversing the first half
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {p q : Track α}

def suffix (H : ℕ) (p : Track α) : Track α := fun a i e => p a (H+i) e
def back (H M : ℕ) (p : Track α) : Track α := fun a i e => M - p a (H-i) e

theorem Rules.suffix (s : Rules V S P p (2*H) M) :
    Rules V S P (suffix H p) H M := by
  refine ⟨fun _ e a i l => s.cap e a (H+i) (by omega),
    fun _ _ e f a v i l => s.same e f a v (H+i) (by omega),
    fun _ e a i l => s.grow e a (H+i) (by omega),
    fun _ e a i l => s.interlace e a (H+i) (by omega),
    fun _ _ e f a v t i l => s.order e f a v t (H+i) (by omega),
    fun _ _ _ _ u i l => s.cross u (H+i) (by omega)⟩

theorem Rules.back (s : Rules V S P p (2*H) M) :
    Rules V S (rev P) (back H M p) H M := by
  refine ⟨fun _ _ _ _ _ => Nat.sub_le ..,?_,?_,?_,?_,?_⟩
  · intro e f m n a eq i l
    exact congrArg (M - ·) (s.same m n a eq _ (by omega))
  · intro e m a i l
    have d := s.grow m a (H-(i+1)) (by omega)
    rw [show H-(i+1)+1 = H-i by omega] at d
    have u := s.cap m a (H-i) (by omega)
    unfold Compression.back; omega
  · intro e m a i l
    have d := s.interlace m (!a) (H-(i+1)) (by omega)
    rw [show H-(i+1)+1 = H-i by omega,Bool.not_not] at d
    have u := s.cap m a (H-i) (by omega)
    unfold Compression.back; omega
  · intro e f m n a eq t i l
    have d := s.order n m a eq.symm t (H-i) (by omega)
    have u := s.cap m a (H-i) (by omega)
    unfold Compression.back; omega
  · intro a e f g t i l
    have z : Turn V S P (!a) g f e := t.rev
    have d := s.cross z (H-(i+1)) (by omega)
    rw [show H-(i+1)+1 = H-i by omega,Bool.not_not] at d
    have u := s.cap t.first a (H-(i+1)) (by omega)
    unfold Compression.back; omega

end
end Voronoi.Compression
