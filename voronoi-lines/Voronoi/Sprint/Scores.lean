import Voronoi.Sprint.Reverse

/-!
# Packing the comparison at either index into the first filled record
-/

namespace Voronoi.Sprint

open Finset Fast Compression Chase
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T U W : Finset α}
variable {P Q : α → α → Prop} {a : Bool} {e f g x y z u v w : α}
variable {c : α → ℕ} {p q : Track α} {Z : Bool → ℕ → α → α}
variable {C : Stamp h}

theorem Frame.pack (d : Frame V S T Q p h M C) (l : 4 ≤ h) (m : e ∈ T) (n : f ∈ T)
    (lt : ∀ i, i+3 ≤ h → Outer p T a (i+1) →
      score h p a (i+1) e < score h p a (i+1) f) :
    filled h p a 0 e < filled h p a 0 f := by
  have t := (imitate (d.stamps _ (d.support.1 m)) (d.stamps _ (d.support.1 n))).sign
    (a:=a) (show 0 ≤ h from Nat.zero_le _)
  by_cases b : high p a 0 e
  · have s := lt 0 (by omega) (d.outer m b (by omega))
    rw [filled,filled,if_pos b,if_pos (t.mp b)]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left s (by decide)) _
  · have x := d.rich.outer (d.stamps _ (d.support.1 m)) (by omega) b
    have s := lt 1 (by omega) (d.outer m x (by omega))
    rw [filled,filled,if_neg b,if_neg (mt t.mpr b)]
    exact Nat.mul_lt_mul_of_pos_left s (by decide)

theorem Frame.adjacent (d : Frame V S T Q p h M C) (l : 4 ≤ h)
    (m : Move V T Q a e f) : filled h p a 0 e < filled h p a 0 f :=
  d.pack l m.old m.new fun _ r o => d.ordered o r m

end
end Voronoi.Sprint
