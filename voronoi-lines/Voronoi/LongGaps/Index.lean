import Voronoi.LongGaps.Reverse

/-!
# Choosing the same interval for all records of one stamp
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

/-- The gap used begins one step after this index. -/
def base (C : Stamp h) (a : Bool) : ℕ :=
  if (C ⟨0,Nat.succ_pos _⟩ a).1 then 0 else 1

theorem base_le (C : Stamp h) (a : Bool) : base C a ≤ 1 := by
  unfold base
  split <;> decide

theorem outer (d : Frame V S T Q p h M C) (l : 4 ≤ h) (m : e ∈ T) (a : Bool) :
    Outer p T a (base C a + 1) := by
  have t := d.stamps _ (d.support.1 m)
  have w : base C a = if high p a 0 e then 0 else 1 := by
    rw [← t]
    simp [base, stamp]
  rw [w]
  split
  next b => exact d.outer m b (by omega)
  next b => exact d.outer m (d.rich.outer t (by omega) b) (by omega)

theorem increase (d : Frame V S T P p h M C) (l : 4 ≤ h)
    (r : Along V S P p h M (k+2)) (s : Reserve V T U P)
    (w : Face V U P n a e f) (t : n ≤ k) :
    4*span p a (base C a+1) e < span p a (base C a+1) f := by
  have b : base C a+3 ≤ h := by have := base_le C a; omega
  have o := outer d l (s.sub w.left) a
  cases n with
  | zero => exact adjacent d o b (move_mono w.zero s.sub)
  | succ n =>
    obtain ⟨g,y⟩ := s.jump w.right a
    exact forward d o b r (w.mono s.sub) (by omega) y

theorem decrease (d : Frame V S T (rev P) p h M C) (l : 4 ≤ h)
    (r : Against V S P p h M (k+2)) (s : Reserve V T U P)
    (w : Face V U P n a e f) (t : n ≤ k) :
    4*span p a (base C a+1) f < span p a (base C a+1) e := by
  have b : base C a+3 ≤ h := by have := base_le C a; omega
  have o := outer d l (s.sub w.left) a
  cases n with
  | zero => exact adjacent d o b (turned (move_mono w.zero s.sub))
  | succ n =>
    obtain ⟨g,y⟩ := s.jump w.right a
    obtain ⟨u,v,z,m,q,j⟩ := s.extra w.left a
    exact backward d o b r (w.mono s.sub) (by omega) y m q j

end
end Voronoi.LongGaps
