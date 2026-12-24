import Voronoi.Fast.Advance

/-!
# Appending a step or an entire path to an increasing arm
-/

namespace Voronoi.Chase

open Finset Fast Compression
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T U W : Finset α}
variable {P Q : α → α → Prop} {a : Bool} {e f g x y z u v w : α}
variable {c : α → ℕ} {p q : Track α} {Z : Bool → ℕ → α → α}

theorem append (l : Arm V S P e a n f) (r : Arm V S P f (role a n) m g) :
    Arm V S P e a (n+m) g := by
  induction n generalizing a e with
  | zero =>
    rw [zero_add]
    rw [l.zero] at r
    exact r
  | succ n ih =>
    obtain ⟨x,eq,t,u⟩ := l.next
    rw [Nat.succ_add]
    exact .step l.root eq t (ih u r)

theorem one (l : Arm V S P e a n f) (m : Move V S P (!(role a n)) f g) :
    Arm V S P e a (n+1) g := by
  exact append l (.step m.old (by simpa using m.keep) m.bigger (.start m.new))

theorem move_mono (l : Move V S P a e f) (s : S ⊆ T) : Move V T P a e f :=
  ⟨s l.old,s l.new,l.keep,l.bigger⟩

theorem follow (s : Supported V T S P) (m : e ∈ S) (a : Bool) :
    ∃ f, Move V T P a e f := by
  obtain ⟨f,n,w,t⟩ := s.2 _ m (!a)
  exact ⟨f,s.1 m,n,w,t⟩

theorem inside (p : Paths V S T P Z h) : S ⊆ T :=
  fun _ m => (p.run m true 0 (Nat.zero_le _)).root

end
end Voronoi.Chase
