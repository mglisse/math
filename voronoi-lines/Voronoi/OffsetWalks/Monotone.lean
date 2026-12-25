import Voronoi.OffsetWalks.Ranks

/-!
# The two endpoint comparisons imply the color comparison
-/

namespace Voronoi.OffsetWalks

open Finset OffsetOrder Fast
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {D : Ranges β}

variable [Fintype β]

theorem compare (p : Ahead D e f) : color D e < color D f := by
  let z := fun i => -D.p i
  have a := (number_weak D.r).mpr p.1
  have b := (number_weak (x:=e.2) (y:=f.2) z).mpr (neg_le_neg p.2.1)
  rcases p.2.2 with i|i
  · exact Nat.add_lt_add_of_lt_of_le ((number_strict _).mpr i) b
  exact Nat.add_lt_add_of_le_of_lt a ((number_strict z).mpr (neg_lt_neg i))

theorem common_row (s : Local D E h) (xb : (x,b) ∈ E) (xd : (x,d) ∈ E)
    (ne : (x,b) ≠ (x,d)) : color D (x,b) ≠ color D (x,d) := by
  obtain ⟨_,⟨q⟩,t,u⟩ := s.adjacent xb xd (.inl rfl)
  have bd : b ≠ d := by rintro rfl; exact ne rfl
  have a := (q.cols t u bd).lt_or_gt.elim (fun v => (q.early t u v).ne')
    (fun v => (q.early u t v).ne)
  intro e
  exact a (neg_injective ((number_eq (fun z => -D.p z)).mp (Nat.add_left_cancel e)))

theorem common_col (s : Local D E h) (xb : (x,b) ∈ E) (yb : (y,b) ∈ E)
    (ne : (x,b) ≠ (y,b)) : color D (x,b) ≠ color D (y,b) := by
  obtain ⟨_,⟨q⟩,t,u⟩ := s.adjacent xb yb (.inr rfl)
  have xy : x ≠ y := by rintro rfl; exact ne rfl
  have a := (q.comparable t u xy).elim (fun k => k.2.ne) (fun k => k.2.ne')
  intro e
  exact a ((number_eq D.r).mp (Nat.add_right_cancel e))

end
end Voronoi.OffsetWalks
